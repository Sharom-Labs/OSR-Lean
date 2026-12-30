"""Read the existing Lean statement and apply its range and head metadata."""

from __future__ import annotations

from functools import cache
import pathlib
import re
import rule_notes
from nonzero.lean_files import Block, split
from range_statements import tokens
from . import range_data, range_notes as range_note_tools

from .config import ROOT
from .lean_terms import lean_cond
from .plan import load_tsv_index
from .range_data import RANGES_PATH
from .range_notes import range_notes
from .read_rules import translate_rule
from .symbols import HEADS


@cache
def text_of(path: pathlib.Path) -> str:
    return path.read_text(encoding="utf-8")


@cache
def files_of(folder: pathlib.Path) -> list[pathlib.Path]:
    return sorted(folder.glob("*.lean"))


def stated_rule(row: list[str]) -> tuple[pathlib.Path, str, str]:
    """The file, the text, and the conditions of a rule's statement, from its row in
    data/layout-v2.tsv."""
    name = row[4].rsplit(".", 1)[-1]
    files = [ROOT / (module.replace(".", "/") + ".lean") for module in (row[2], row[3])]
    # A variant can be stated with its proof, or in another file of the section.
    for path in files + [f for f in files_of(files[0].parent) if f not in files]:
        text = text_of(path)
        if f"def {name} : CalculusRule" not in text:  # much faster than the expressions below, which all have it
            continue
        for form in (r" where\n(?:(?!\n\n).)*?\n  conditions := (\[.*?\])\n  \w+ :=.*?(?=\n\n)",
                     r" :=\s*\{ ?[\w.]+ with(?:(?!\n\n).)*? conditions := (.*?) ?\}(?=\n\n)"):
            if m := re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CalculusRule{form}", text, re.M | re.S):
                # What follows the conditions would be taken for a part of them, and lost.
                if re.search(r"\n\s*\w+ :=", m[1]):
                    raise ValueError(f"{row[0]}: conditions must be the last field of the statement")
                return path, m[0], m[1]
        # A rule without conditions has no line for them.
        if (m := re.search(rf"^def {re.escape(name)} : CalculusRule where\n(?:(?!\n\n).)*(?=\n\n)", text, re.M | re.S)) \
                and "\n  conditions := " not in m[0]:
            return path, m[0], "[]"
    raise ValueError(f"{row[0]} has no statement in a form that {RANGES_PATH.name} can change")


class WrittenRules:
    """Read a written variant's constructor without parsing it for replacement."""

    def __init__(self, rows: dict[str, list[str]]) -> None:
        self.rows = {row[4]: row for row in rows.values()}
        self.blocks = cache(self.read_blocks)
        self.declaration = cache(self.find_declaration)

    @staticmethod
    def read_blocks(path: pathlib.Path) -> list[Block]:
        return split(path.read_text(encoding="utf-8"), path) if path.is_file() else []

    def find_declaration(self, name: str) -> Block:
        row = self.rows[name]
        paths = [ROOT / (module.replace(".", "/") + ".lean") for module in row[2:4]]
        paths = dict.fromkeys([*paths, *sorted(paths[0].parent.glob("*.lean"))])
        found = [b for path in paths for b in self.blocks(path) if b.kind == "def" and b.name == name
                 and self.constructor(list(tokens(b.text)), name, parameters=False) is not None]
        if len(found) != 1:
            raise ValueError(f"{row[0]}: expected one written CalculusRule declaration, found {len(found)}")
        return found[0]

    @staticmethod
    def constructor(words: list[str], name: str, *, parameters: bool = True) -> list[str] | None:
        """The expression following the result type of a rule or a rule helper."""
        names = {name, name.rsplit(".", 1)[-1], name.removeprefix("OSR.Rubi.")}
        for i, word in enumerate(words[:-1]):
            if word != "def" or words[i+1].removeprefix("_root_.") not in names:
                continue
            depth = 0
            for j in range(i+2, len(words)-2):
                if words[j] == ":" and depth == 0:
                    if (words[j+1] in {"CalculusRule", "OSR.Calculus.CalculusRule"}
                            and words[j+2] in {":=", "where"}):
                        return words[j+3:]
                    return None
                if not parameters:
                    return None
                depth += int(words[j] in {"(", "[", "{"}) - int(words[j] in {")", "]", "}"})
            break
        return None

    @staticmethod
    def resolve(token: str, block: Block, names) -> str | None:
        ns, opened = block.scope
        parts = ns.split(".") if ns else []
        if token.startswith("_root_."):
            return token[7:] if token[7:] in names else None
        candidates = [".".join([*parts[:i], token]) for i in range(len(parts), -1, -1)]
        return next((n for n in [*candidates, *(f"{n}.{token}" for n in opened)] if n in names), None)

    def helper(self, token: str, block: Block) -> Block | None:
        """A constructor helper can be defined locally or in a directly imported module."""
        imports = re.findall(r"^(?:public )?import ([\w.]+)",
                             block.path.read_text(encoding="utf-8"), re.M)
        paths = [block.path, *(ROOT / (module.replace(".", "/") + ".lean") for module in imports)]
        helpers = {b.name: b for path in dict.fromkeys(paths) for b in self.blocks(path)
                   if b.kind == "def" and b.name.rsplit(".", 1)[-1] == token.rsplit(".", 1)[-1]}
        helper = helpers.get(self.resolve(token, block, helpers))
        if helper is None:
            return None
        words = list(tokens(helper.text))
        head = words[words.index("def")+2:]
        body = self.constructor(words, helper.name)
        # Only follow constructors that actually update their first rule argument.
        if (head[:1] == ["("] and head[2:4] == [":", "CalculusRule"] and body is not None
                and any(body[i:i+3] == ["{", head[1], "with"] for i in range(len(body)-2))):
            return helper
        return None

    @staticmethod
    def explicit_fields(body: list[str]) -> tuple[bool | None, bool]:
        """An absent conditions field is distinct from an explicit empty list."""
        fields = {word: i+2 for i, word in enumerate(body[:-1])
                  if word in {"conditions", "legacyId"} and body[i+1] == ":="
                  and (i == 0 or body[i-1] != "let")}
        has_legacy = "legacyId" in fields
        if (i := fields.get("conditions")) is None:
            return None, has_legacy
        while body[i:i+1] == ["("]:
            i += 1
        if body[i:i+2] == ["[", "]"]:
            i += 2
            while body[i:i+1] == [")"]:
                i += 1
            # An empty list can also be the left operand of a nonempty append.
            return body[i:i+1] == ["++"] and body[i+1:i+3] != ["[", "]"], has_legacy
        return bool(body[i:]), has_legacy

    def fields(self, block: Block, seen: frozenset[str] = frozenset()) -> tuple[bool, bool]:
        """Whether the constructor sets nonempty conditions and has a legacy locator."""
        if block.name in seen:
            return False, False
        body = self.constructor(list(tokens(block.text)), block.name) or []
        has_conditions, has_legacy = self.explicit_fields(body)
        if has_conditions is not None and has_legacy:
            return has_conditions, has_legacy

        # Record updates can retain a registered parent's fields. Some written variants
        # call a rule constructor with that parent as its first argument instead.
        updates = [i+1 for i in range(len(body)-2) if body[i] == "{" and body[i+2] == "with"]
        parent = next((p for i in updates if (p := self.resolve(body[i], block, self.rows))), None)
        helper = None
        if parent is None:
            args = body[1:] if body[:1] == ["{"] else body
            if len(args) >= 2:
                parent = self.resolve(args[1], block, self.rows)
                if parent is not None:
                    helper = self.helper(args[0], block)
                    # A reference in an unrelated expression is not inheritance.
                    if helper is None:
                        parent = None
        seen = seen | {block.name}
        if has_conditions is None and helper is not None:
            helper_body = self.constructor(list(tokens(helper.text)), helper.name) or []
            has_conditions, helper_legacy = self.explicit_fields(helper_body)
            has_legacy |= helper_legacy
        if has_conditions is None and parent is not None:
            has_conditions, _ = self.fields(self.declaration(parent), seen)
        return bool(has_conditions), has_legacy or parent is not None

    def validate(self, row: list[str], ranges, findings: list[str]) -> None:
        rid = row[0]
        if not all(test == "written" and guard.strip() not in {"", "-"} and reason.strip() not in {"", "-"}
                   for test, guard, _, _, reason in ranges):
            raise ValueError(f"{RANGES_PATH.name}: invalid written conditions for {rid}: "
                             "all rows must be written and give a condition and a reason")
        if not any(note.startswith(("strengthened:", "corrected:", "result:")) for note in findings):
            raise ValueError(f"{RANGES_PATH.name}: invalid written conditions for {rid}: missing variant finding")
        has_conditions, has_legacy = self.fields(self.declaration(row[4]))
        if not has_conditions or not has_legacy:
            missing = "nonempty conditions" if not has_conditions else "legacyId or registered parent"
            raise ValueError(f"{RANGES_PATH.name}: invalid written conditions for {rid}: missing {missing}")

def legacy_id(row: list[str], text: str) -> str:
    """The legacyId in the text of a statement; `s!"{name}:2"` has the string `name` of a file of the section."""
    legacy = re.search(r'legacyId := some (?:s!)?"([^"]*)"', text)[1]
    if name := re.search(r"\{([\w.]+)\}", legacy):
        section = (ROOT / (row[2].replace(".", "/") + ".lean")).parent
        found = (re.search(rf'def {re.escape(name[1])} : String := "([^"]*)"', text_of(f))
                 for f in files_of(section))
        legacy = legacy.replace(name[0], next(m[1] for m in found if m))
    return legacy


def with_heads(files: dict, path: pathlib.Path, name: str) -> None:
    """Give a rule its (empty) list of heads: Cond.defined is a core v2 construct, so the rule is
    proved by CalculusRule.HoldsForAllExponentsWithHeads."""
    whole = files.get(path) or path.read_text(encoding="utf-8")
    if re.search(rf"def {re.escape(name)}\.heads\b", whole):
        return
    end = whole.index("\n\n", re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CalculusRule", whole, re.M).start())
    whole = (whole[:end] + f"\n\n/-- The heads `{name}` uses, with their registered meanings. -/\n"
             f"noncomputable def {name}.heads : List OSR.HeadSemantics := []" + whole[end:])
    if "import OSR.HeadSemantics\n" not in whole:
        whole = whole.replace("public import ", "public import OSR.HeadSemantics\npublic import ", 1)
    files[path] = whole


def ranged_files(files: dict, layout: list[list[str]]) -> None:
    """Add to `files` the statements and notes that data/condition-ranges.tsv changes."""
    rows = {c[0]: c for c in layout}
    written = WrittenRules(rows)
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    notes = rule_notes.read()

    def flat(t):
        return re.sub(r"\.int\((-?\d+)\)", r".int\1", re.sub(r"\s+", "", t)).replace("]++[", ",")
    for i, rs in range_data.RANGES.items():
        if i not in rows:
            raise ValueError(f"{RANGES_PATH.name}: no such rule: {i}")
        if any(r[0] == "written" for r in rs):
            written.validate(rows[i], rs, notes.get(i, []))
            continue
        path, text, old = stated_rule(rows[i])
        main = text if "legacyId" in text else stated_rule(rows[i.removesuffix("Nondegenerate")])[1]
        legacy = legacy_id(rows[i], main)
        where, n = legacy.split(":", 1)[1].rsplit(":", 1)
        src = (rel_idx[(where.removesuffix(".m"), int(n))] if legacy.startswith("rubi@")
               else list_idx[(where, int(n))])
        d, rubi = translate_rule(src[1:], legacy, i), translate_rule(src[1:], legacy)
        # A condition of the rule that the statement did without stays out.
        keep = [c for c in d["conditions"]
                if c in d["ranged"] or c not in rubi["conditions"] or flat(lean_cond(c)) in flat(old)]
        if not any(x.startswith("strengthened:") for x in notes.get(i, [])):  # a variant names its conditions itself
            range_note_tools.check_added(i, rs, keep, rubi["conditions"], d["marked"])
        new = "[" + ",\n    ".join(lean_cond(c) for c in keep) + "]"
        if flat(old) != flat(new):
            if old not in text:
                raise ValueError(f"{i} has no line for its conditions; state it again")
            whole = files.get(path) or path.read_text(encoding="utf-8")
            files[path] = whole.replace(text, text.replace(old, new))
        if "'defined'" in str(keep):
            with_heads(files, path, rows[i][4].rsplit(".", 1)[-1])
        update_heads(files, path, rows[i][4].rsplit(".", 1)[-1], d["heads"])
        gone = ["range", "added: ", "added over "] + ([] if d["signs"] else ["signs: "]) + (
            ["nonzero: "] if any(r[0] in ("pattern", "all") for r in rs) else []) + (
            ["conditions: "] if any(r[0] == "all" for r in rs) else [])
        notes[i] = [x for x in notes.get(i, []) if not x.startswith(tuple(gone))] + range_notes(
            rs, rubi["conditions_text"], not keep)
    if range_data.RANGES:
        notes = {i: [x.strip() for x in xs] for i, xs in notes.items()}
        files[rule_notes.PATH] = rule_notes.render(notes, rule_notes.keys())


def update_heads(files: dict, path: pathlib.Path, name: str, heads: list) -> None:
    """Drop the heads from the list of a stated rule that its new conditions no longer have.

    The export wants exactly the heads of the rule, but takes any list for a rule without heads."""
    if not heads:
        return
    whole = files.get(path) or path.read_text(encoding="utf-8")
    m = re.search(rf"^noncomputable def {re.escape(name)}\.heads : List OSR\.HeadSemantics := \[(.*)\]$", whole, re.M)
    if m and m[1]:
        used = {HEADS[h][0] for h in heads}
        kept = ", ".join(h for h in m[1].split(", ") if h in used)
        if used <= set(m[1].split(", ")) and kept != m[1]:
            files[path] = whole[:m.start(1)] + kept + whole[m.end(1):]
