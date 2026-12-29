"""Describe how a statement reads Rubi tests, patterns and results."""

from __future__ import annotations

from .config import GENERATOR
from .lean_terms import and_list, expr_text, ff

# The texts of OSR/IntegrationFindings.lean.
COND_FINDING = ("conditions: RUBI's {} become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.")
REC_FINDING = ('residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.')

HEURISTIC_FINDING = (
    "heuristic: RUBI's {tests} only steer its choice between rules by the form of terms and have no "
    "fixed mathematical meaning; they are not stated (read as satisfied). A counterexample refutes the "
    "rule as RUBI applies it only if it also passes {them}.")


STATED2_NOTE = (" with its second batch of semantics (LinearQ, D and Coefficient of a linear "
                "term, form tests, user options)")


V2_NOTE = " with core v2 constructs (docs/core-v2.md)"


def tied_findings(rule: dict) -> list[str]:
    return [f"identity: RUBI's {ff(c)} compares {v} with {ff(e)} as functions of x (Mathematica's "
            f"PossibleZeroQ of the difference), so {v} is stated as {ff(e)}."
            for v, e, c in rule.get("tied", ())]


def findings(rule: dict) -> list[str]:
    out = ["stated: transcribed mechanically by " + GENERATOR
           + (V2_NOTE if rule.get("v2") else STATED2_NOTE if rule["features"] else "")
           + " from the vendored rule list."]
    out += findings_v2(rule) if rule.get("v2") else rule["shapes"]
    if rule["integrals"]:
        out.append(REC_FINDING)
    if rule["conditions_text"]:
        out.append(COND_FINDING.format(rule["conditions_text"]))
    if rule["numeric_independent"]:
        vs = rule["numeric_independent"]
        out.append(
            f"independence: {', '.join(vs)} {'is' if len(vs) == 1 else 'are'} not in the v0.1 FreeQ list, "
            f"but RUBI's numeric conditions on {'it' if len(vs) == 1 else 'them'} only hold for numbers, "
            f"so the v1 rule declares {'it' if len(vs) == 1 else 'them'} independent of x.")
    if rule["eq_independent"]:
        vs = rule["eq_independent"]
        out.append(
            f"independence: {', '.join(vs)} {'is' if len(vs) == 1 else 'are'} not in the v0.1 FreeQ list and "
            f"no condition constrains {'it' if len(vs) == 1 else 'them'}; the v1 rule declares "
            f"{'it' if len(vs) == 1 else 'them'} independent of x, so it states only the instances where "
            f"{'it does' if len(vs) == 1 else 'they do'} not depend on x.")
    if rule["unbound"]:
        vs = rule["unbound"]
        out.append(
            f"independence: RUBI's FreeQ list also names {and_list(vs)}, which neither the pattern nor the "
            f"rest of the rule uses; the statement leaves {'it' if len(vs) == 1 else 'them'} out.")
    if rule["heuristics"]:
        tests = [ff(h) for h in rule["heuristics"]]
        out.append(HEURISTIC_FINDING.format(tests=and_list(tests),
                                            them="it" if len(tests) == 1 else "them"))
    for v, cs in sorted(rule["linear"].items()):
        kept = ("ne", ("var", cs[-1]), ("int", 0)) in rule["conditions"]  # not if a range row replaces them
        if len(cs) == 2:
            v0, v1 = cs
            out.append(
                f"linear: RUBI's LinearQ[{v}, x] holds when {v} is a polynomial of degree 1 in x "
                f"(PolyQ[{v}, x, 1]: degree 1 and NeQ[Coefficient[{v}, x, 1], 0]). Every such {v} has "
                f"the value {v0} + {v1} x with {v0} and {v1} free of x, so {v} is stated as {v0} + {v1} x "
                f"with {v0} and {v1} independent of x" + (f" and the condition {v1} ≠ 0 (relation1#neq, read on "
                "values as NeQ is)" if kept else "") + f"; Coefficient[{v}, x, k] is read as {v0}, {v1} or 0 for k = 0, 1 or "
                f"more.")
        else:
            v0, v1, v2 = cs
            out.append(
                f"quadratic: RUBI's QuadraticQ[{v}, x] holds when {v} is a polynomial of degree 2 in x "
                f"(PolyQ[{v}, x, 2]) that is not a monomial c x^2 (Coefficient[{v}, x, 0] and "
                f"Coefficient[{v}, x, 1] not both the literal 0). Every such {v} has the value "
                f"{v0} + {v1} x + {v2} x^2 with {v0}, {v1} and {v2} free of x, so {v} is stated so, with "
                f"{v0}, {v1} and {v2} independent of x" + (f" and the conditions {v2} ≠ 0 and ({v0} ≠ 0 or "
                f"{v1} ≠ 0), read on values as NeQ is" if kept else "") + f"; Coefficient[{v}, x, k] is read as {v0}, {v1}, "
                f"{v2} or 0 for k = 0, 1, 2 or more.")
    out += tied_findings(rule)
    if "identity" in rule["features"]:
        out.append("identity: RUBI's EqQ and NeQ between terms that depend on x compare them as "
                   "functions of x (Mathematica's PossibleZeroQ of the difference); both are "
                   "polynomials in x here, so they are compared coefficient by coefficient, each "
                   "comparison read on values (EqQ: every coefficient equal; NeQ: some coefficient "
                   "different).")
    if "D" in rule["features"]:
        out.append("derivative: RUBI's D[u, x] of a polynomial u in x is read as its derivative, "
                   "computed by the sum, product and power rules.")
    if rule["form_tests"]:
        tests = [ff(h) for h in rule["form_tests"]]
        out.append(
            f"form tests: RUBI's {and_list(tests)} only {'tests' if len(tests) == 1 else 'test'} "
            "whether a term is already written in the normal form the rule rewrites it into, "
            "which leaves its value unchanged; read as satisfied, the statement covers the "
            "instances in either form.")
    if rule["options"]:
        tests = [ff(h) for h in rule["options"]]
        out.append(
            f"option: RUBI's {and_list(tests)} {'tests a user setting' if len(tests) == 1 else 'test user settings'} "
            "($UseGamma, False by default) that chooses between equivalent forms of the result and has "
            "no mathematical meaning; read as satisfied (under Not too), the statement covers the "
            "instances RUBI applies the rule to under either setting.")
    if rule["signs"]:
        out.append("signs: RUBI's PosQ[u] and NegQ[u] are read on the values of the metavariables, as "
                   "u > 0 and u < 0 (relation1#gt); RUBI also applies them to symbolic terms by their form, "
                   "which the v1 conditions do not reproduce.")
    if rule["helpers"]:
        out.append(f"helpers: RUBI's {and_list(rule['helpers'])} are read as the value they compute "
                   "(Dist[u, v] and ExpandIntegrand[u, v, x] as u v, Unintegrable[u, x] as the residual "
                   "integral of u, the others as their first argument).")
    if rule["with"]:
        out.append("local constants: the constants of RUBI's With are substituted into the result.")
    if rule["roots"]:
        out.append("roots: RUBI's Rt[u, n] is read as the principal root, root(u, 2) for n = 2 and u^(1/n) "
                   "otherwise; RUBI chooses among the n-th roots by the form of u.")
    if rule["fractional"] or rule["nint_exponents"]:
        why = []
        if rule["fractional"]:
            why.append("the integrand has the non-integer exponent" + ("s " if len(rule["fractional"]) > 1 else " ")
                       + and_list(rule["fractional"]))
        if rule["nint_exponents"]:
            why.append("the conditions require the exponent" + ("s " if len(rule["nint_exponents"]) > 1 else " ")
                       + and_list(rule["nint_exponents"]) + " not to be an integer")
        out.append("non-integer powers: " + " and ".join(why) + "; v1 interprets arith1#power at integer "
                   "exponents only, so the integrand is never defined under v1 and a v1 proof would be "
                   "vacuous. Prove the rule under fractional_powers/1.")
    if rule["optional"]:
        vs = [v + "." for v in rule["optional"]]
        out.append(f"matching: the optional wildcard{'s' if len(vs) > 1 else ''} "
                   f"{and_list(vs).replace(', and ', ' and ')} of the v0.1 pattern "
                   f"{'are ordinary metavariables' if len(vs) > 1 else 'is an ordinary metavariable'}; "
                   "the v1 rule does not match the instances with RUBI's default "
                   f"value{'s' if len(vs) > 1 else ''}.")
    return out


def findings_v2(rule: dict) -> list[str]:
    out = []
    heads = rule["heads"]
    stmt = ("v2: the rule uses core v2 constructs; it is stated by CalculusRule.HoldsForIntegerExponentsWithHeads (and CalculusRule.HoldsForAllExponentsWithHeads "
            "under fractional_powers/1) with the head list `<rule>.heads`")
    stmt += (" (" + and_list(heads) + ")" if heads else
             " (empty: a condition says only that a term has a value)" if "'defined'" in str(rule["conditions"]) else
             " (empty: only function metavariables)" if rule["funcs"] or not rule.get("excluded") else
             " (empty: the rule only leaves out points)")
    if rule["domains"] != ["real", "complex"]:
        stmt += f", over {and_list(['ℝ' if d == 'real' else 'ℂ' for d in rule['domains']])} only: " \
                "a head it uses has no meaning in the other domain"
    out.append(stmt + ". CalculusRule.Holds and CalculusRule.HoldsForAllExponents do not apply to it.")
    if rule["funcs"]:
        fs = rule["funcs"]
        out.append(
            f"function metavariables: RUBI's {and_list(fs)} may depend on x; "
            f"{'it is' if len(fs) == 1 else 'they are'} stated as function metavariables "
            f"(Expr.fn) applied to {'its' if len(fs) == 1 else 'their'} arguments, so the "
            "statement covers every function, with every domain.")
    out += rule["shapes"]
    for name, arg in rule["integer_parts"]:
        out.append(
            f"integer parts: RUBI's IntPart[u] and FracPart[u] = u - IntPart[u] (of {expr_text(arg)}) "
            "depend on how u is written (IntPart is 0 for a symbol); they are stated as "
            f"{name}(u) and u - {name}(u) with the condition that {name}(u) is an integer, "
            f"{name} being a function metavariable. So the statement holds for every integer in "
            "place of IntPart[u], RUBI's choice included. A counterexample refutes the rule as "
            "RUBI applies it only if its integer is RUBI's.")
    if any(c[0] == "pred" and c[1] == "osr1#identity" for c in rule["conditions"]):
        out.append(
            "identity: RUBI's EqQ between terms that depend on x compares them as functions of x; "
            "it is stated as osr1#identity (both sides defined at every x, and equal).")
    if any(c[0] == "pred" and c[1] == "osr1#agree" for c in rule["conditions"]):
        out.append(
            "agreement: RUBI's EqQ between terms that depend on x compares them as terms; it is stated as "
            "osr1#agree (the two are equal wherever both are defined). At least as general as RUBI's test.")
    out += tied_findings(rule)
    if rule.get("real_empty"):
        out.append(
            "conditions: over ℝ the rule has no instance (data/no-instance.tsv), so a proof there "
            f"would be vacuous. {rule['real_empty']}")
    if rule["syntactic"]:
        tests = [ff(h) for h in rule["syntactic"]]
        out.append(
            f"syntactic: RUBI's {and_list(tests)} only {'tests' if len(tests) == 1 else 'test'} how "
            "terms are written, to steer RUBI between rules, and "
            f"{'implies' if len(tests) == 1 else 'imply'} nothing about values; read as satisfied "
            "(a stronger statement). A counterexample refutes the rule as RUBI applies it only if it "
            f"also passes {'it' if len(tests) == 1 else 'them'}.")
    if rule["integrability"]:
        tests = [ff(h) for h in rule["integrability"]]
        out.append(
            f"integrability: RUBI's {and_list(tests)} only "
            f"{'asks' if len(tests) == 1 else 'ask'} whether the residual integrals avoid "
            "hypergeometric (or Appell) functions, to keep RUBI's recursion elementary; "
            f"{'it implies' if len(tests) == 1 else 'they imply'} nothing about the identity and "
            f"{'is' if len(tests) == 1 else 'are'} read as satisfied (a stronger statement). A "
            "counterexample refutes the rule as RUBI applies it only if it also passes "
            f"{'it' if len(tests) == 1 else 'them'}.")
    if rule["inlined"]:
        tests = [ff(h) for h in rule["inlined"]]
        out.append(
            f"inlined: RUBI's {and_list(tests)} {'is' if len(tests) == 1 else 'are'} stated by "
            "RUBI's own definition (PolyQ[u, x, n] := PolyQ[u, x] && EqQ[Exponent[u, x], n] && "
            "NeQ[Coefficient[u, x, n], 0], data/vendor/rubi/IntegrationUtilityFunctions.m), the "
            "comparisons read on values.")
    if rule["expansions"]:
        out.append(
            f"expansion: RUBI's {and_list(rule['expansions'])} rewrite a term into an equal one "
            "(an expansion, not an integration step); read as the value of the term "
            "(u, or u v for two terms). Certifying the expansion is not part of this rule.")
    if rule["shared"]:
        out.append(
            "sharing: a residual integral bound by RUBI's With (IntHide or Int) is used again inside "
            "a later residual integrand; the rule has the shape antiderivShared.")
    if any(c[0] == "nrat" for c in rule["conditions"]):
        out.append("irrationality: RUBI's Not[RationalQ[u]] is read on values (Cond.nrat: u is "
                   "defined and not a rational number), as Not[IntegerQ] is.")
    return out
