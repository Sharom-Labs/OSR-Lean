"""Read Rubi tests and record where they only select a rule."""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

from .context import EARLIER, TESTS

class TestReadings:
    # -------------------------------------------------------------- tests and constants

    def content(self):
        """RemoveContent[t, x]: t without its constant factor."""
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "RemoveContent"}
        for t in found.values():
            k = self.constant("k", t[1], lambda c: ["NeQ", c, 0])
            self.result(lambda z: ["Multiply", k, t[1]] if z == t else z)
            of = "a function metavariable of the " + (
                "parameters" if isinstance(k[1], str) else "leading coefficient of the term")
            self.note(f"constant factor: RUBI's RemoveContent[{infix(t[1])}, x] is the term divided by a constant "
                      f"factor, which depends on how it is written. It is stated as {k[0]} times the term, {k[0]} "
                      f"being any constant other than 0 ({of}). More general "
                      "than RUBI's rule; the factor does not change the derivative of the logarithm. A "
                      "counterexample refutes the rule as RUBI applies it only if its constant is RUBI's.")

    def absolute(self):
        def f(t):
            if isinstance(t, list) and t[0] == "Sign" and len(t) == 2:
                self.note(f"sign: RUBI's {infix(t)} is stated as {infix(t[1])}/|{infix(t[1])}|.")
                return ["Multiply", t[1], ["Power", ["Abs", t[1]], -1]]
            return t
        self.R = rewrite(self.R, f)

    def tests(self):
        """Conditions that only choose the rule."""
        bound = names(self.P) | self.functions | {f[0] for f in self.witness_terms()} | self.freeq()
        dropped = []

        def test(c) -> bool:
            if not isinstance(c, list):
                return False
            if c[0] in TESTS or c[0] == "RationalFunctionQ":
                return True
            if c[0] in ("NeQ", "RationalQ") and any(self.moving(a) for a in c[1:]):
                return True
            unbound = {n for n in names(c) if n and n[0].isalpha() and n[0].islower()} - bound - {self.x}
            if unbound and not heads(c) & {"Coeff", "Expon"}:
                return True
            return False

        def relax(c, negative=False):
            if not isinstance(c, list):
                return c
            if test(c):
                return "True"
            if c[0] == "Not":
                inner = c[1]
                if any(test(s) or isinstance(s, list) and s[0] in ("FreeQ", *DROPPED_NEGATIVE, *DROPPED)
                       or isinstance(s, list) and s[0] == "EqQ" and any(self.moving(a) for a in s[1:])
                       for s in walk(inner)):
                    return "True"
                return c
            if c[0] == "And":
                rest = [r for r in map(relax, c[1:]) if r != "True"]
                return "True" if not rest else rest[0] if len(rest) == 1 else ["And", *rest]
            if c[0] == "Or":
                arms = [relax(a) for a in c[1:]]
                if "True" in arms or any(isinstance(a, list) and a[0] == "FreeQ" for a in arms):
                    return "True"
                return ["Or", *arms]
            return c
        out = []
        for c in self.cs:
            if c[0] in ("FreeQ", "PolyQ", "DifferentiableQ", "AgreeQ", "ApartQ", "AboveQ", "StatedAboveQ",
                        "PiecewiseLinearQ"):
                out.append(c)
                continue
            r = relax(c)
            if r != c:
                dropped.append(c)
            if r != "True":
                out.append(r)
        self.cs = out
        if dropped:
            one = len(dropped) == 1
            it = "it" if one else "them"
            self.note(
                f"syntactic: RUBI's {'; '.join(infix(c) for c in dropped)} only {'chooses' if one else 'choose'} "
                f"this rule over others, and the identity does not rely on {it}; the tests of form in {it} are "
                "read as satisfied. More general than RUBI's rule: a counterexample refutes the rule as RUBI "
                f"applies it only if it also passes {it}.")

    def witness_terms(self) -> list:
        return [t for t in walk(["List", self.R, *self.cs]) if isinstance(t, list) and t[0] in self.witnesses]

    def polynomial_functions(self):
        """PolynomialQ as PolyQ."""
        self.cs = [["PolyQ", *c[1:]] if c[0] == "PolynomialQ" else c for c in self.cs]

    def derivative_in_result(self):
        """D[u, x] in the result of a function u that the pattern does not differentiate."""
        polys = {name(str(c[1] if isinstance(c[1], str) else c[1][0])) for c in self.cs if c[0] == "PolyQ"}
        seen = {n for s in walk(["List", self.P, self.R]) if isinstance(s, list) and s[0] == "D"
                for n in names(["List", s[1]])}
        for v in sorted(seen - polys - self.differentiated - {self.x}):
            if not (self.function_wildcard(v) or v in self.functions):
                continue
            tests = names(["List", *(c for c in self.cs if c[0] in ("DifferentiableQ", "PiecewiseLinearQ",
                                                                    "LinearQ", "QuadraticQ"))])
            in_pattern = {n for s in walk(self.P) if isinstance(s, list) and s[0] == "D" for n in names(["List", s[1]])}
            if v in tests or v in in_pattern:
                continue
            self.cs.append(["DifferentiableQ", v if v not in self.functions else [v, self.x]])
            self.note(f"derivative: the result has the derivative of {v}; the statement has the condition that {v} "
                      "is differentiable where it is defined (osr1#differentiable), which RUBI leaves to the "
                      "terms that can occur.")

    def earlier(self):
        if self.key in EARLIER and self.tests_kept:
            c, why = EARLIER[self.key]
            self.cs.append(term(c))
            self.note(why)

    def weaker(self):
        """4.3.1.2 #11: an Or of five cases, 67 clauses as a conjunctive normal form."""
        if self.key == "4.3.1.2 #11":
            c = next(c for c in self.cs if c[0] == "Or")
            self.cs[self.cs.index(c)] = ["LtQ", "m", 0]
            self.note(f"condition: RUBI's {infix(c)} is an alternative of five cases, in each of which m < 0; it is "
                      "stated as m < 0. More general than RUBI's rule: a counterexample refutes the rule as RUBI "
                      "applies it only if it also passes RUBI's condition.")

    def positive_index(self):
        if self.key in ("4.1.7 #44*", "4.1.7 #18"):
            self.cs.append(["GtQ", "n", 0])
            self.note("condition: RUBI's rule asks only that n/2 is an integer. A negative n does not occur (a "
                      "negative power of sin is a power of csc, which other rules take), and the sum is empty "
                      "for it; so the statement has the condition n > 0.")
