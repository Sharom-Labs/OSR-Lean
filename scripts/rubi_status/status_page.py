"""Render status notes and the section tables in STATUS.md."""

from __future__ import annotations

from collections.abc import Callable

from .codes import ORDER, SITE_URL, fmt

# ---------------------------------------------------------------- STATUS.md

def proved(c: dict) -> int:
    """Proved for every exponent (with or without a provisional mapping)."""
    return c.get("p", 0) + c.get("pv", 0)


def integer_only(c: dict) -> int:
    return c.get("i", 0) + c.get("iv", 0)


def provisional(c: dict) -> int:
    return c.get("pv", 0) + c.get("iv", 0)


def toolchain(m: dict) -> str:
    return "Lean " + m["lean_toolchain"].split(":")[-1] + ", Mathlib `" + m["mathlib_revision"][:7] + "`"


def snapshot(m: dict) -> str:
    at = f" at commit `{m['commit']}`" if m["commit"] else ""
    return f"the export of the main line{at} ({toolchain(m)})"


def exponent_note(m: dict) -> str:
    """What "proved" and "integer exponents only" mean, with the record split."""
    x = m["exponent_classes"]["R"]
    ext = (f" or under the non-integer power extension (`fractional_powers/1`, "
           f"{fmt(m['extension_records'])} records)" if m["extensions"] else "")
    return ("OSR v1 reads a power only at integer exponents, so a v1 proof of a rule with a symbolic "
            "exponent, such as (a+b x)^m, says nothing about m = 1/2. A rule counts as proved only if a "
            "proof covers every exponent: a v1 proof whose exponents are all integers (constants, or "
            f"variables the rule's conditions force to be integers){ext}. Over ℝ that means every real "
            "exponent: a non-integer power needs a positive base (a negative base with a non-integer "
            "exponent is undefined in the reals, so such instances are excluded, not unproved). Over ℂ it "
            "means every complex exponent, with the principal power: bases on the branch cut (the "
            "non-positive reals) are excluded except for integer exponents. Other v1 proofs count as proved for integer exponents only. Of the "
            f"{fmt(sum(x.values()))} v1 records proved over ℝ, {fmt(x['literal'])} have only constant "
            f"integer exponents, {fmt(x['forced'])} have symbolic exponents that their conditions force to "
            f"be integers, and {fmt(x['free'])} have exponents that may be non-integers."
            + refuted_note(m) + special_note(m))


def refuted_note(m: dict) -> str:
    """Rows with a counterexample under the extension; empty if there are none."""
    r = m.get("extension_refuted", {})
    if not any(r.values()):
        return ""
    return (f" Under the extension, {fmt(r.get('R', 0))} rules are refuted over ℝ and "
            f"{fmt(r.get('C', 0))} over ℂ: a counterexample at a non-integer exponent. Such a rule "
            "counts as refuted unless another of its records is proved (a v1 proof for integer exponents, "
            "or a proved variant), whose status it keeps.")


def special_note(m: dict) -> str:
    """What "refuted, but may hold at ordinary points" means; empty if no rule has it."""
    if not m["rubi"]["C"].get("b"):
        return ""
    return (" Over ℂ, a rule counts as refuted but possibly right at ordinary points if its counterexample "
            "lies on a branch cut or at an isolated point and numerical tests found no other clear failure "
            "(`data/complex-special-points.tsv`): log x fails as an antiderivative of 1/x at x = -1, where the "
            "complex logarithm jumps.")


def unstated(m: dict) -> list[str]:
    """The statuses of rules with no statement that occur anywhere ("nm", "ns"), as table columns."""
    return [k for k in ("nm", "ns") if m["rubi"]["R"].get(k)]


def range_note(m: dict) -> str:
    """For how many proved rules the exact range of the parameters is known."""
    R, C = m["ranges"]["R"], m["ranges"]["C"]
    return ("A proof shows that a rule's conditions are sufficient, not that they are necessary. "
            f"For {fmt(R['exact'])} of the proved rules over ℝ and {fmt(C['exact'])} over ℂ, tests with sampled "
            "values, not proofs, show that the conditions are exact: the formula fails for all other parameters, "
            "or there is no condition and it holds wherever both sides have a value. "
            f"They are only known to be sufficient for {fmt(R['sufficient'])} over ℝ and {fmt(C['sufficient'])} "
            f"over ℂ. The other {fmt(R[''])} and {fmt(C[''])} have not been examined "
            "(`data/condition-ranges.tsv`).")


def extra_note(m: dict) -> str:
    """How many of the proved rules are proved only with a further condition."""
    e, R, C = m["extra"], m["rubi"]["R"], m["rubi"]["C"]
    return (f"Of the {fmt(proved(R))} rules proved over ℝ, {fmt(e['R'])} are proved only with an extra condition, and "
            f"of the {fmt(proved(C))} over ℂ, {fmt(e['C'])}: the proof is of a variant that asks for something the "
            "statement of the rule does not, such as a denominator that is not 0, or the statement itself has "
            "such a condition, which RUBI's tests do not imply. The status page shows the "
            "condition next to each of these rules.")


def content_note(m: dict) -> str:
    """What the three statuses mean that say a proof, or RUBI's rule, says less than it seems."""
    R, C = m["rubi"]["R"], m["rubi"]["C"]

    def count(key: str) -> str:
        return f"{fmt(R.get(key, 0))} over ℝ and {fmt(C.get(key, 0))} over ℂ"

    parts = []
    if R.get("cu") or C.get("cu"):
        parts.append(f"**Proved for constant u only** ({count('cu')}): Rubi's rule holds for any function u of x "
                     "(sometimes called v, w, or Fx), and the proof covers only the case that u is a constant.")
    if R.get("ex") or C.get("ex"):
        parts.append(f"**Holds if the expansion is right** ({count('ex')}): Rubi's answer is the integral of the "
                     "expanded integrand, and what the expansion is depends on the case. The proof covers every "
                     "expansion that has the value of the integrand near every point near which the integrand has "
                     "one. It does not check Rubi's expansion: that has to be done for each integral.")
    if R.get("re") or C.get("re"):
        parts.append(f"**Only restates the integral** ({count('re')}): Rubi's answer is the same integral, rewritten, "
                     "for example with the integrand expanded. The statement does not say what the rewritten "
                     "integrand is, so it says only that the integral equals itself. That is proved, but it does "
                     "not check Rubi's step.")
    if R.get("no") or C.get("no"):
        parts.append(f"**Rubi gives no answer** ({count('no')}): the rule returns the integral as it is, so there "
                     "is nothing to prove.")
    return "These groups are not counted as proved:\n\n" + "\n".join(f"- {x}" for x in parts) if parts else ""


def table_columns(m: dict) -> list[tuple[str, str, Callable[[dict], int]]]:
    """(domain, heading, count) for each column; a status that no rule has gets no column."""
    def plain(key: str) -> Callable[[dict], int]:
        return lambda c: c.get(key, 0)

    labels = {k: m["labels"][k][0].upper() + m["labels"][k][1:] for k in unstated(m)}
    columns = [("R", "ℝ proved", proved), ("R", "ℝ integer exponents only", integer_only),
               ("R", "ℝ proved on part of the domain", plain("pd")),
               ("R", "ℝ constant u only", plain("cu")), ("R", "ℝ if the expansion is right", plain("ex")), ("R", "ℝ only restates", plain("re")),
               ("R", "ℝ refuted", plain("r")),
               ("R", "ℝ unproved", plain("u")), ("R", "ℝ unsupported", plain("x")),
               ("R", "ℝ no answer", plain("no")), ("R", "ℝ not applicable", plain("na")), *(("R", v, plain(k)) for k, v in labels.items()),
               ("C", "ℂ proved", proved), ("C", "ℂ integer exponents only", integer_only),
               ("C", "ℂ constant u only", plain("cu")), ("C", "ℂ if the expansion is right", plain("ex")), ("C", "ℂ only restates", plain("re")),
               ("C", "ℂ refuted", plain("r")), ("C", "ℂ refuted, may hold at ordinary points", plain("b")),
               ("C", "ℂ unproved", plain("u")), ("C", "ℂ unsupported", plain("x")),
               ("C", "ℂ no answer", plain("no")), ("C", "ℂ not applicable", plain("na"))]
    return [c for c in columns if c[2](m["rubi"][c[0]])]


def table_head(m: dict, first: str) -> list[str]:
    columns = table_columns(m)
    return ["| " + " | ".join([first, "Rules", *(name for _, name, _ in columns)]) + " |",
            "|---|" + "--:|" * (1 + len(columns))]


def table_row(m: dict, name: str, k: dict) -> str:
    counts = [fmt(count(k[domain])) for domain, _, count in table_columns(m)]
    return "| " + " | ".join([name, fmt(k["total"]), *counts]) + " |"


def sec_name(s: dict) -> str:
    return f"{s['num']} {s['title']}" + (" (Rubi 4.16.1 numbering)" if s.get("old") else "")


def placement(m: dict) -> str:
    return (f"The scope is every rule of the Rubi 4.17.3.0 release (`data/rubi-release-rules.tsv`, "
            f"{fmt(m['release_rules'])} rules) and of the rule list (`data/rubi-rules.tsv`, "
            f"{fmt(m['list_rules'])} rules, from Rubi 4.16.1 and a later maintenance revision). Rules with "
            "the same pattern, conditions, and result, up to the names of pattern variables, are the same "
            f"rule and are counted once: {fmt(m['home_release'])} at their section and number in the release, "
            f"{fmt(m['home_416'])} that the release lacks at their Rubi 4.16.1 place, and {fmt(m['home_list'])} "
            f"at their place in the list. {fmt(m['release_only'])} rules are in the release only.")


def status_md(data: dict) -> str:
    m = data["meta"]
    t = m["rubi"]
    lines = [
        "# Status of Rubi's integration rules",
        "",
        "<!-- Generated by scripts/status_inventory.py; do not edit. -->",
        "",
        f"Status of Rubi's {fmt(m['rubi_rules'])} distinct integration rules, per domain, "
        f"from {snapshot(m)}, which has {fmt(m['records'])} rule records. {placement(m)} "
        "A rule counts as proved if it, or a strengthened or corrected variant of it, has a Lean proof. "
        "A variant that covers only a special case, such as one with two parameters equal, does not count. "
        "Proofs on working branches appear here after the next export. "
        f"The status page is <{SITE_URL}>; [CONTRIBUTING.md](CONTRIBUTING.md) explains how to help.",
        "",
        "| Status | ℝ | ℂ |",
        "|---|--:|--:|",
    ]
    for k in ORDER:
        r, c = t["R"].get(k, 0), t["C"].get(k, 0)
        if r or c:
            lines.append(f"| {m['labels'][k]} | {fmt(r)} | {fmt(c)} |")
    lines.append(f"| **total** | {fmt(t['total'])} | {fmt(t['total'])} |")
    if note := content_note(m):
        lines += ["", note]
    lines += ["", extra_note(m), "", exponent_note(m), "", range_note(m)]
    lines += [
        "",
        "## By chapter",
        "",
        *table_head(m, "Chapter"),
    ]
    for c in data["chapters"]:
        if c["rubi"]["total"]:
            lines.append(table_row(m, f"{c['num']} {c['title']}", c["rubi"]))
    lines += [
        "",
        "## By section",
        "",
        "Proved means proved for every exponent. The counts include proofs whose symbol mapping is "
        "provisional: the proof is complete, but the meaning OSR gives to a symbol is not settled. In the other "
        "proofs each symbol has its standard meaning, checked by this project against a source that the export "
        "names, or a convention of OSR that the export states, such as a > b over ℂ between real values only. "
        "Conditions can be narrower than necessary. Unsupported rules use a function or a Rubi construct OSR has no semantics for "
        "(the status page names it). Rules that are not applicable use the imaginary unit, which has no real "
        "value, or have no instance in that domain (`data/no-instance.tsv`), or no point where both sides have a "
        "value there (`data/no-common-domain.tsv`). "
        "Sections follow the Rubi 4.17.3.0 release. A section marked Rubi 4.16.1 numbering holds rules "
        "that the release lacks, under their 4.16.1 section.",
    ]
    for c in data["chapters"]:
        secs = [s for s in data["sections"] if s["ch"] == c["num"] and s["rubi"]["total"]]
        if not secs:
            continue
        lines += [
            "",
            f"### {c['num']} {c['title']}",
            "",
            *table_head(m, "Section"),
        ]
        for s in secs:
            lines.append(table_row(m, sec_name(s).replace("|", "\\|"), s["rubi"]))
    lines.append("")
    return "\n".join(lines)
