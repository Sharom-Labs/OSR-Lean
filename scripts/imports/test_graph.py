#!/usr/bin/env python3
"""Tests of scripts/imports/graph.py, on small graphs made up here: `python3 scripts/imports/test_graph.py`."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from imports.graph import (ANY, PRIVATE, PUBLIC, PUBLIC_META, UMBRELLA, Graph, Import, Uses, lost, opened, parse,  # noqa: E402
                           passed_on, render, wanted)

PUB, PLAIN = (lambda m, **k: Import(m, True, **k)), (lambda m, **k: Import(m, False, **k))


def uses(*needs, **k) -> Uses:
    return Uses(frozenset(needs), **k)


def graph(**modules) -> Graph:
    return Graph([(m.replace("_", "."), list(i)) for m, i in modules.items()])


class Headers(unittest.TestCase):
    TEXT = "module\n\npublic import OSR.B\nimport OSR.A -- shake: keep (why)\n\n@[expose] public section\n\ntheorem t : True := trivial\n"

    def test_parts(self):
        h = parse(self.TEXT)
        self.assertEqual(h.imports, (PUB("OSR.B"), PLAIN("OSR.A", keep="-- shake: keep (why)")))
        self.assertTrue(h.is_module)
        self.assertTrue(h.after.lstrip().startswith("@[expose]"))

    def test_render_is_stable(self):
        for text in (self.TEXT, "theorem t : True := trivial\n", "/- A comment. -/\n\n@[expose] public section\n",
                     "module\n\n/-! Title -/\n", "/-\nCopyright\n-/\nmodule\n\nimport OSR.A\n/-! Title -/\n",
                     "module -- shake: keep-downstream\nimport OSR.A\n-- a word on B\nimport OSR.B\n\nopen OSR\n"):
            once = render(parse(text), [PLAIN("OSR.C"), PUB("OSR.B")])
            self.assertEqual(once, render(parse(once), [PLAIN("OSR.C"), PUB("OSR.B")]))
            self.assertEqual(list(parse(once).imports), [PUB("OSR.B"), PLAIN("OSR.C")])
            self.assertTrue(parse(once).is_module)
            for line in text.splitlines():  # nothing but imports gets lost
                self.assertTrue(not line.strip() or "import " in line or line in once, line)

    def test_modifiers(self):
        for line in ("import A", "public import A", "meta import A", "public meta import A", "import all A"):
            self.assertEqual(str(parse(f"module\n{line}\n").imports[0]), line)

    def test_several_on_one_line_and_text_that_looks_like_an_import(self):
        h = parse("module\nimport A\n\n/-! import B -/\nimport_tactic\n")
        self.assertEqual(h.imports, (PLAIN("A"),))


class Choice(unittest.TestCase):
    def setUp(self):
        # Top sees Low through Mid; Side imports Low for its proofs only
        self.g = graph(OSR_Low=[], OSR_Mid=[PUB("OSR.Low")], OSR_Side=[PLAIN("OSR.Low")], OSR_Other=[], OSR_Top=[PUB("OSR.Mid")])

    def pick(self, u: Uses, old=(), providers=None):
        return wanted(self.g, "OSR.New", u, list(old), providers or {})

    def test_implied_and_unused(self):
        got = self.pick(uses(("OSR.Low", PUBLIC), ("OSR.Mid", PUBLIC)), [PUB("OSR.Low"), PUB("OSR.Mid"), PUB("OSR.Other")])
        self.assertEqual(got, [PUB("OSR.Mid")])

    def test_public_only_if_needed(self):
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC), ("OSR.Mid", PRIVATE))), [PUB("OSR.Low"), PLAIN("OSR.Mid")])

    def test_plain_imports_are_not_passed_on(self):
        got = self.pick(uses(("OSR.Low", PRIVATE), ("OSR.Side", PRIVATE)))
        self.assertEqual(got, [PLAIN("OSR.Low"), PLAIN("OSR.Side")])

    def test_a_name_in_the_text(self):
        self.assertEqual(self.pick(uses(("OSR.Low", ANY))), [PLAIN("OSR.Low")])
        self.assertEqual(self.pick(uses(("OSR.Low", ANY), ("OSR.Mid", PUBLIC))), [PUB("OSR.Mid")])

    def test_meta(self):
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC_META))), [PUB("OSR.Low", meta=True)])

    def test_keep(self):
        old = [PLAIN("OSR.Other", keep="-- shake: keep")]
        self.assertEqual(self.pick(uses(("OSR.Low", PUBLIC)), old), [PUB("OSR.Low"), *old])

    def test_attributes(self):
        u = uses(("OSR.Low", PUBLIC), indirect=frozenset({"OSR.Other", "Mathlib.X"}))
        self.assertEqual(self.pick(u), [PUB("OSR.Low")])
        self.assertEqual(self.pick(u, [PUB("OSR.Other")]), [PUB("OSR.Low"), PLAIN("OSR.Other")])

    def test_open_namespace(self):
        u = uses(("OSR.Low", PUBLIC), namespaces=(("OSR.N", "N"),))
        self.assertEqual(self.pick(u, providers={"OSR.N": {"OSR.Top", "OSR.Other"}}), [PUB("OSR.Low"), PLAIN("OSR.Other")])
        self.assertEqual(self.pick(u, providers={"OSR.N": {"OSR.Low"}}), [PUB("OSR.Low")])
        self.assertEqual(self.pick(u), [PUB("OSR.Low")])

    def test_the_chosen_module_is_reported(self):
        u, chosen = uses(("OSR.Low", PUBLIC), namespaces=(("OSR.N",),)), set()
        wanted(self.g, "OSR.New", u, [], {"OSR.N": {"OSR.Low"}}, chosen)
        self.assertEqual(chosen, set())   # it is there anyway: nothing to choose
        wanted(self.g, "OSR.New", u, [], {"OSR.N": {"OSR.Top", "OSR.Other"}}, chosen)
        self.assertEqual(chosen, {"OSR.Other"})

    def test_an_open_namespace_makes_no_cycle(self):
        u = uses(namespaces=(("OSR.N",),))
        self.assertEqual(wanted(self.g, "OSR.Low", u, [], {"OSR.N": {"OSR.Mid", "OSR.Other"}}), [PLAIN("OSR.Other")])
        self.assertEqual(wanted(self.g, "OSR.Low", u, [], {"OSR.N": {"OSR.Mid"}}), [])

    def test_shared_files_do_not_open_rules(self):
        stated = "OSR.Rubi.Chapter01.Section01_01_01_01.StatedRule033"
        g = Graph([(stated, []), ("OSR.Low", []), ("OSR.Big", [PUB("OSR.Low")])])
        u = uses(namespaces=(("OSR.N",),))
        self.assertEqual(wanted(g, "OSR.Toolkit.X", u, [], {"OSR.N": {stated, "OSR.Big"}}), [PLAIN("OSR.Big")])

    def test_many_mathlib_modules(self):
        names = [f"Mathlib.M{n}" for n in range(8)]
        g = Graph([*((m, []) for m in names), (UMBRELLA, [PUB(m) for m in names[:7]])])
        needs = [(m, PRIVATE) for m in names]
        self.assertEqual(wanted(g, "OSR.New", uses(*needs), [], {}), [PLAIN("Mathlib.M7"), PLAIN(UMBRELLA)])
        self.assertEqual(len(wanted(g, "OSR.New", uses(*needs[:4]), [], {})), 4)
        self.assertEqual(wanted(g, "OSR.New", uses(*needs[1:], ("Mathlib.M0", PUBLIC)), [], {}),
                         [PUB("Mathlib.M0"), PLAIN("Mathlib.M7"), PLAIN(UMBRELLA)])

    def test_stable(self):
        u = uses(("OSR.Low", PUBLIC), ("OSR.Side", PRIVATE), indirect=frozenset({"OSR.Other"}))
        once = self.pick(u, [PUB("OSR.Other"), PUB("OSR.Top")])
        self.assertEqual(once, self.pick(u, once))


    def test_init_needs_no_import(self):
        g = graph(Init_Core=[], OSR_New=[])
        u = uses(("Init.Core", PRIVATE), namespaces=(("Nat",),))
        self.assertEqual(wanted(g, "OSR.New", u, [], {"Nat": {"Init.Core"}}), [])
        self.assertEqual(render(parse("theorem t : True := trivial\n"), []), "module\n\ntheorem t : True := trivial\n")


class Others(unittest.TestCase):
    """A header of a shared file must not break the files that rely on it."""

    def setUp(self):
        self.old = [PUB("OSR.A"), PUB("OSR.B")]
        self.g = graph(OSR_A=[], OSR_B=[], OSR_Shared=self.old, OSR_Mid=[PUB("OSR.Shared")], OSR_User=[PUB("OSR.Mid")])
        self.uses = {"OSR.User": uses(("OSR.B", PRIVATE), ("OSR.Shared", PUBLIC)), "OSR.Mid": uses()}

    def test_lost(self):
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [], self.uses, {}), {"OSR.B": {"OSR.User"}})
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [PLAIN("OSR.B")], self.uses, {}), {"OSR.B": {"OSR.User"}})
        self.assertEqual(lost(self.g, "OSR.Shared", self.old, [PUB("OSR.B")], self.uses, {}), {})

    def test_passed_on(self):
        kept, relying = passed_on(self.g, "OSR.Shared", self.old, [PLAIN("OSR.B")], self.uses, {})
        self.assertEqual((kept, relying), ([PUB("OSR.B")], {"OSR.User"}))
        self.assertEqual(passed_on(self.g, "OSR.Shared", kept, [PLAIN("OSR.B")], self.uses, {})[0], kept)

    def test_the_graph_stays_as_it_was(self):
        before = list(self.g.reach)
        lost(self.g, "OSR.Shared", self.old, [], self.uses, {})
        self.assertEqual(before, self.g.reach)


class Opens(unittest.TestCase):
    def test_forms(self):
        text = "open OSR.A B hiding x\nopen scoped C in\nopen D (y z)\n-- open E\n/- open F -/\nnamespace OSR.T\nopen OSR.T\n"
        plain = {min(names, key=len) for names in opened(text)}
        self.assertEqual(plain, {"OSR.A", "B", "C", "D"})

    def test_relative(self):
        self.assertIn("OSR.T.K", next(n for n in opened("namespace OSR.T\nopen K\n")))


class AloneOrTogether(unittest.TestCase):
    """fix_imports gives a file the same header, whether it is looked at alone or with others."""
    # User opens OSR.N and uses nothing else of it.  Big declares names there, and so does Small, which User's
    # imports don't reach; Above does too, but it imports User.
    LIBRARY = {"OSR.Low": ([], []), "OSR.Big": ([PUB("OSR.Low")], ["OSR.N"]), "OSR.Small": ([], ["OSR.N"]),
               "OSR.User": ([PLAIN("OSR.Big")], []), "OSR.Other": ([PLAIN("OSR.Small")], []),
               "OSR.Above": ([PLAIN("OSR.User")], ["OSR.N"]), UMBRELLA: ([], [])}
    TEXTS = {m: render(parse("theorem t : True := trivial\n"), i) for m, (i, _) in LIBRARY.items()}
    TEXTS["OSR.User"] += "open OSR.N\n"

    def setUp(self):
        import fix_imports as f
        self.f, self.asked = f, []
        built = f.Compiled(Path(__file__), Path(__file__))   # any file that exists
        path = lambda m: mock.Mock(read_text=lambda encoding: self.TEXTS[m])  # noqa: E731
        ours = [m for m in self.LIBRARY if m != UMBRELLA]
        for name, value in {"ask": self.ask, "built": lambda m: built, "Remembered": mock.Mock(return_value=mock.Mock(get=lambda *_: None)),
                            "sources": lambda: {m: path(m) for m in ours},
                            "dependents": lambda m: {"OSR.Above"} if m == "OSR.User" else set()}.items():
            patch = mock.patch.object(f, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def ask(self, request: dict) -> list[dict]:
        self.asked.append(request)
        examined, seen = [m for m, _ in request["modules"]], []

        def visit(m):
            if m not in seen:
                for i in self.LIBRARY[m][0]:
                    visit(i.module)
                seen.append(m)
        for m in [*request["load"], *examined]:
            visit(m)
        return [*({"module": m, "imports": [(i.module, i.public, i.meta, i.all) for i in self.LIBRARY[m][0]]} for m in seen),
                *({"namespacesOf": m, "found": self.LIBRARY[m][1]} for m in seen),
                *({"needsOf": m, "needs": [], "doubtful": [], "mentions": [], "indirect": [], "declares": 1} for m in examined)]

    def header(self, *files: str) -> list[Import]:
        facts = self.f.survey({m: self.f.built(m) for m in files}, {m: self.TEXTS[m] for m in files})
        return self.f.plan("OSR.User", list(parse(self.TEXTS["OSR.User"]).imports), facts).imports

    def test_same_header(self):
        self.assertEqual(self.header("OSR.User", "OSR.Other"), [PLAIN("OSR.Small")])
        self.assertEqual(self.header("OSR.User"), [PLAIN("OSR.Small")])

    def test_only_files_that_have_nothing_to_do_with_each_other_go_together(self):
        after = {"OSR.Low": {"OSR.Big", "OSR.Both"}, "OSR.Small": {"OSR.Both"}, "OSR.Big": {"OSR.Both"}}
        root = Path("/project")
        with mock.patch.multiple(self.f, ROOT=root, dependents=lambda m: after.get(m, set())), \
                mock.patch.object(self.f.check_file, "imports_of", lambda f: []):
            groups = self.f.apart([root / f"OSR/{n}.lean" for n in ("Low", "Small", "Other")])
        self.assertEqual([[f.stem for f in fs] for fs in groups], [["Low", "Other"], ["Small"]])

    def test_the_whole_library_only_if_there_is_a_choice(self):
        self.f.survey({"OSR.Other": self.f.built("OSR.Other")}, {"OSR.Other": self.TEXTS["OSR.Other"]})
        self.assertEqual(len(self.asked), 1)


if __name__ == "__main__":
    unittest.main()
