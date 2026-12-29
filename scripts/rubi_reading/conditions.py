"""Read disjunctions, denominators, factors and other conditions."""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

from .context import NOT_FREE, STRAY_FACTOR, plain

class ConditionReadings:
    # -------------------------------------------------------------- conditions

    def alternatives(self):
        """If in a condition, and If[FractionQ[n], Denominator[n], 1]."""
        def f(t):
            if isinstance(t, list) and t[0] == "If" and len(t) == 4 and t[1][0] == "RationalQ" \
                    and t[3][0] == "SumSimplerQ":
                self.note(f"condition: RUBI's {infix(t)} is read as {infix(t[2])} for a rational "
                          f"{infix(t[1][1])}; for any other one RUBI's SumSimplerQ only chooses the rule, and "
                          "is read as satisfied. More general than RUBI's rule.")
                return ["Or", ["Not", t[1]], t[2]]
            return t
        self.cs = [rewrite(c, f) for c in self.cs]
        forms = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "If"
                 and t[1][0] == "FractionQ" and t[2] == ["Denominator", t[1][1]] and t[3] == 1}
        for t in forms.values():
            n = t[1][1]
            k = self.constant("k", n, lambda c: ["IGtQ", c, 0])
            self.cs.append(["Or", ["Not", ["RationalQ", n]], ["EqQ", k, ["Denominator", n]]])
            self.result(lambda z: k if z == t else z)
            self.note(f"denominator: RUBI's {infix(t)} is the denominator of {n} for a rational {n}, and 1 for "
                      f"any other. It is stated as a positive integer k (a function metavariable of {n}) that is "
                      f"the denominator of {n} if {n} is rational. More general than RUBI's rule for a {n} "
                      "that is not rational: any positive integer.")

    def denominators(self):
        """Denominator[p] where the conditions do not make p rational; Numerator and Denominator of a term."""
        def rational(t):
            return any(isinstance(c, list) and c[0] in ("RationalQ", "FractionQ") and t in c[1:] for c in self.cs)
        found = {repr(t[1]): t[1] for t in walk(["List", self.R, *self.cs]) if isinstance(t, list)
                 and t[0] in ("Numerator", "Denominator") and len(t) == 2 and not rational(t[1])}
        for t in found.values():
            own = plain(t)
            s = self.constant("k" if isinstance(t, str) else "s", own, lambda c: ["NeQ", c, 0])
            if isinstance(t, str):
                self.cs.append(["Or", ["Not", ["RationalQ", t]], ["EqQ", s, "\u0004"]])
                self.note(f"denominator: RUBI's Denominator[{t}] is the denominator of {t} for a rational {t}, and "
                          f"for any other one it depends on how {t} is written. It is stated as a constant "
                          f"{s[0]} ≠ 0 (a function metavariable of {t}) that is the denominator of {t} if {t} is "
                          f"rational. More general than RUBI's rule for a {t} that is not rational.")
            else:
                self.note(f"quotient: RUBI's Numerator and Denominator of {infix(own)} depend on how that term "
                          f"is written; it is their quotient. The denominator is stated as a constant "
                          f"{s[0]} ≠ 0 (a function metavariable of the term's parameters), and the numerator as "
                          "the product of it and the term. More general than RUBI's rule: it covers every way "
                          "to write the quotient.")
            self.result(lambda z: s if z == ["Denominator", t] else times(s, own) if z == ["Numerator", t]
                        else ["Denominator", t] if z == "\u0004" else z)

    def missing_freeq(self):
        v = NOT_FREE.get(self.key)
        if v:
            self.cs.append(["FreeQ", ["List", v], self.x])
            self.note(f"correction: RUBI's rule has no FreeQ test for {v} and also matches with a {v} that "
                      f"depends on x, for which it is wrong; so the statement has the condition that {v} is "
                      "free of x.")

    def stray_factor(self):
        if self.key in STRAY_FACTOR:
            self.R = rewrite(self.R, lambda t: 1 if t == "u" else t)
            self.note("correction: the residual integrand of RUBI's rule has the factor u, which its pattern "
                      "does not bind, so RUBI's result contains the symbol u; stated without it.")

    def misprint(self):
        """8.1 #69: the condition for g + h x to be a multiple of d + e x."""
        if self.key == "8.1 #69":
            c = next(c for c in self.cs if c[0] == "EqQ")
            self.cs[self.cs.index(c)] = term("EqQ[e*g - d*h, 0]")
            self.cs.append(["FreeQ", ["List", "h"], self.x])
            self.note(f"correction: RUBI's rule has {infix(c)} and no FreeQ test for h, and its result does not "
                      "contain h. The result is right where g + h x is a multiple of d + e x, that is, where "
                      "e g - d h = 0; stated with that condition and with h free of x.")

    def two_forms(self):
        """9.1 #7: Not[RationalQ[p]] and RationalQ[Simplify[p]]."""
        for c in list(self.cs):
            if c[0] == "RationalQ" and isinstance(c[1], list) and c[1][0] == "Simplify" \
                    and ["Not", ["RationalQ", c[1][1]]] in self.cs:
                p = c[1][1]
                self.cs.remove(["Not", ["RationalQ", p]])
                self.note(f"syntactic: RUBI's Not[RationalQ[{p}]] and RationalQ[Simplify[{p}]] say that {p} is a "
                          "rational number that is not yet written as one; stated as RationalQ on values.")

    def common_factor(self):
        """1.3.3 #19, #20: Rx = PolyGCD[Px, Qx, x]."""
        gcds = [t for t in walk(self.R) if isinstance(t, list) and t[0] == "PolyGCD"]
        if not gcds:
            return
        _, p, q, x = g = gcds[0]
        r, a, b = self.fresh("R"), self.fresh("A"), self.fresh("B")
        self.functions |= {r, a, b}
        self.cs = [c for c in self.cs if c not in (["NeQ", g, 1], ["PolyQ", p, x], ["PolyQ", q, x])]
        self.R = rewrite(self.R, lambda t: [a, x] if t == ["PolynomialQuotient", p, g, x]
                         else [b, x] if t == ["PolynomialQuotient", q, g, x] else [r, x] if t == g else t)
        self.bind(p, ["Multiply", [r, x], [a, x]])
        self.bind(q, ["Multiply", [r, x], [b, x]])
        self.cs += [["PolyQ", [f, x], x] for f in (r, a, b)]
        self.note(f"common factor: RUBI's Rx is the greatest common divisor of the polynomials {p} and {q}. They "
                  f"are stated as {p} = {r} {a} and {q} = {r} {b}, {r}, {a}, and {b} being function metavariables "
                  "with the condition rubi1#PolyQ. More general than RUBI's rule: any common factor.")

    def rational_root(self):
        """1.3.2 #4, #5: S = Root[cubic, 3] with RationalQ[S]."""
        for t in [t for t in walk(self.R) if isinstance(t, list) and t[0] == "Root"][:1]:
            s = self.constant("S", t[1])
            self.result(lambda z: s if z == t else z)
            self.cs.append(["EqQ", replace(t[1], self.x, s), 0])
            self.note("root of a cubic: RUBI's S is one root (by Mathematica's order) of a cubic polynomial, and "
                      "the rule asks that it is rational. It is stated as a rational constant S (a function "
                      "metavariable of the coefficients) at which the cubic is 0. More general than RUBI's rule: "
                      "any rational root.")

    def lowest_power(self):
        """r = Expon[P, x, Min]: P = x^r Q."""
        found = {repr(t): t for t in walk(["List", self.R, *self.cs]) if isinstance(t, list) and t[0] == "Expon"
                 and len(t) == 4 and t[3] == "Min"}
        for t in found.values():
            p = t[1]
            r = self.parameter("r", lambda v: ["IGtQ", v, 0])
            power = ["Power", self.x, r]
            self.result(lambda z: r if z == t else z)
            self.cs = [c for c in self.cs if c not in (["IGtQ", r, 0], ["GtQ", r, 0])] + [["IGtQ", r, 0]]
            quotient = "\u0006"
            self.R = rewrite(self.R, lambda z: quotient if z == ["Multiply", p, ["Power", power, -1]] else z)
            self.R = replace(replace(self.R, p, ["Multiply", power, p]), quotient, p)
            keep, self.cs = self.cs, []
            stated = self.R
            self.bind(p, "\u0005")
            self.R, self.cs = stated, keep
            self.P = replace(self.P, "\u0005", ["Multiply", power, p + "_"])
            self.note(f"lowest power: RUBI's r is the lowest exponent of the polynomial {p}. {p} is stated as "
                      f"x^r {p}, with a polynomial {p} and an integer r > 0. More general than RUBI's rule: any "
                      "power of x that divides the polynomial.")
