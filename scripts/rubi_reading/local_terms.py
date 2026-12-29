"""Read Rubi terms before substituting local bindings."""

from __future__ import annotations

from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

from .context import ANY_CONSTANTS, ANY_ROOT, MEMBER_OF_X, VALUES, index_of, sets

class LocalTerms:
    # -------------------------------------------------------------- before the locals are substituted

    def terms(self):
        """Constructs with one reading wherever they occur."""
        def f(t):
            if isinstance(t, float) and t.is_integer():
                self.note(f"number: RUBI's pattern has the floating-point number {t}, a misprint of {int(t)}; "
                          f"read as {int(t)}.")
                return int(t)
            if not isinstance(t, list):
                return t
            if t[0] in ("EqQ", "NeQ") and len(t) == 2:
                self.note(f"correction: RUBI's {infix(t)} has one argument, and so never holds or fails; it is "
                          "read as a comparison with 0, which RUBI's rule means.")
                return [*t, 0]
            if t[0] in VALUES:
                self.note(f"expansion: RUBI's {t[0]} returns an equal term written differently; it is read as "
                          "the value of the term.")
                return VALUES[t[0]](*t[1:])
            if t[0] == "Block" and len(t) == 3:
                self.note("syntactic: RUBI's Block only sets an option while it computes; read as its body.")
                return t[2]
            if t[0] == "OddQ" and len(t) == 2:
                return ["IntegerQ", ["Multiply", ["Add", t[1], -1], ["Power", 2, -1]]]
            if t[0] == "Factorial" and len(t) == 2:
                self.note("factorial: RUBI's z! is Gamma[z + 1].")
                return ["Gamma", ["Add", t[1], 1]]
            if t[0] in ("IntegerPart", "FractionalPart") and len(t) == 2:
                return ["IntPart" if t[0] == "IntegerPart" else "FracPart", t[1]]
            if t[0] in ("Numer", "Denom") and len(t) == 2:
                return ["Numerator" if t[0] == "Numer" else "Denominator", t[1]]
            return t
        self.everywhere(f)

    def locals_first(self):
        """The forms of With and Module that `flatten` does not know."""
        def f(t):
            if not isinstance(t, list):
                return t
            if t[0] == "Condition" and len(t) == 3:
                own = sets(t[2])  # Not[FalseQ[Set[r, e]]]
                if own:
                    t = [t[0], t[1], replace_sets(t[2])]
                    for s in own:
                        t = ["With", ["List", s], t]
                return t
            if t[0] == "CompoundExpression" and len(t) == 3 and t[1][0] == "Set":
                return ["With", ["List", t[1]], t[2]]
            if t[0] == "ReplaceAll" and isinstance(t[2], list) and t[2][0] == "List":
                out = t[1]
                for r in t[2][1:]:
                    out = replace(out, r[1], r[2])
                self.note("syntactic: RUBI's Module only gives the coefficients other names while it expands "
                          "the integrand; read without it.")
                return out
            if t[0] == "Module" and len(t) == 3:
                inner = {s[1] for s in sets(t[2])} | index_of(t[2])
                used = names(["List", t[2]])
                return [t[0], ["List", *(s for s in t[1][1:] if isinstance(s, list) or (
                    s in used and s not in inner))], t[2]]
            return t

        def replace_sets(t):
            return rewrite(t, lambda s: s[1] if isinstance(s, list) and s[0] == "Set" else s)
        if "IntHide" not in heads(self.R):
            self.R = rewrite(self.R, f)

    def guard_integral(self):
        """4.7.5 #72: With[{w = Int[…]}, … /; CalculusFreeQ[w, x]] only tests an integral."""
        R = self.R
        if not (isinstance(R, list) and R[0] == "With" and len(R[1]) == 2 and isinstance(R[2], list)
                and R[2][0] == "Condition" and R[2][2] == ["CalculusFreeQ", R[1][1][1], self.x]):
            return
        self.R = R[2][1]
        u = ["FunctionOfTrig", "u", self.x]
        half = ["Tan", ["Multiply", u, ["Power", 2, -1]]]
        self.cs.append(["FunctionOfQ", ["Multiply", half, ["Power", ["FreeFactors", half, self.x], -1]], "u",
                        self.x])
        self.note("syntactic: RUBI computes the integral once and takes the rule only if the result has no "
                  "unevaluated integral; read as satisfied. RUBI's SubstFor writes u as a function of "
                  "tan(v/2), v being the linear term.")

    def member_of_x(self):
        if self.key not in MEMBER_OF_X:
            return
        self.cs = [["MemberQ", c[1], "F"] if c[0] == "MemberQ" else c for c in self.cs]
        self.note("correction: RUBI's test is MemberQ[{…}, x], which never holds, since x is the variable of "
                  "integration; read as MemberQ[{…}, F], which the rule means.")

    def integrals_of_sums(self):
        """Sum[Int[f], …], a finite sum, as the integral of the sum."""
        def integrand(t):
            if isinstance(t, list) and t[0] == "Int":
                return t[1]
            if isinstance(t, list) and t[0] == "Add" and all(integrand(a) is not None for a in t[1:]):
                return ["Add", *(integrand(a) for a in t[1:])]
            return None

        def f(t):
            if not (isinstance(t, list) and t[0] == "Sum" and integrand(t[1]) is not None):
                return t
            self.note("sum of integrals: RUBI's finite Sum of integrals is stated as the residual integral of "
                      "the sum, which is the same for a finite sum.")
            return ["Int", ["Sum", integrand(t[1]), t[2]], self.x]
        self.R = rewrite(self.R, f)

    def root_of_quotient(self):
        """r = Numerator[Rt[t, n]] and s = Denominator[Rt[t, n]] inside a sum or for ANY_ROOT, where t is
        a/b or -a/b: b r^n = a s^n or b r^n = -a s^n."""
        if "Sum" not in heads(self.R) and self.key not in ANY_ROOT:
            return
        roots = {repr(t[1]): t[1] for t in walk(self.R) if isinstance(t, list)
                 and t[0] in ("Numerator", "Denominator") and isinstance(t[1], list) and t[1][0] == "Rt"}
        for t in roots.values():
            u, n = t[1], t[2] if len(t) > 2 else 2
            *_, above, (_, below, _) = u
            nonzero, free = ANY_ROOT.get(self.key, "s"), self.key in ANY_CONSTANTS
            # Without the relation, the other one of r and s needs a condition that it has a value.
            other = [lambda c: ["Defined", c]] if free else []
            s, r = (self.constant(v, t, *([lambda c: ["NeQ", c, 0]] if v == nonzero else other)) for v in "sr")
            if not free:
                self.cs.append(["EqQ", ["Multiply", below, ["Power", r, n]],
                                times(*([-1] if self.negative(u) else []), above, ["Power", s, n])])
            self.result(lambda z: r if z == ["Numerator", t] else s if z == ["Denominator", t] else z)
            begin = f"root: RUBI's r and s are the numerator and the denominator of {infix(t)}, as it is written. "
            if free:
                self.note(f"{begin}The formula holds for any two constants r and s (function metavariables of a and b) "
                          f"with {nonzero} ≠ 0. More general than RUBI's rule.")
                continue
            own, which = ("a, b, and n", f"{infix(n)}-th") if n == "n" else ("a and b", ("square", "cube")[n - 2])
            relation = f"{infix(below)} r^{infix(n)} = {infix(times(*([-1] if self.negative(u) else []), above))} s^{infix(n)}"
            self.note(f"{begin}They are stated as constants r and s (function metavariables of {own}) with "
                      f"{nonzero} ≠ 0 and {relation}. More general than RUBI's rule: any {which} root, written as "
                      "any quotient.")

    @staticmethod
    def negative(t) -> bool:
        return isinstance(t, list) and t[0] == "Multiply" and t[1] == -1

    def symbolic_roots(self):
        """Rt[u, n] with an n that is not a number, or for ANY_ROOT: any r with r^n = u."""
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "Rt" and len(t) == 3
                 and (self.key in ANY_ROOT or not isinstance(t[2], int))}
        for t in found.values():
            r = self.constant("r", t, *([lambda c: ["NeQ", c, 0]] if ANY_ROOT.get(self.key) else []))
            self.cs.append(["EqQ", ["Power", r, t[2]], t[1]])
            self.result(lambda z: r if z == t else z)
            self.note(f"root: RUBI's {infix(t)} is stated as a constant r (a function metavariable of its "
                      f"parameters) with r^({infix(t[2])}) = {infix(t[1])}. More general than RUBI's rule: "
                      "any such root, not only the principal one.")

    def unit_powers(self):
        """(-1)^z for a z that is not an integer: exp(i Pi z)."""
        def f(t):
            if isinstance(t, list) and t[0] == "Power" and t[1] == -1 and isinstance(t[2], list) \
                    and not self.is_integer_term(t[2]):
                self.note("power of -1: Mathematica's (-1)^z is exp(i Pi z), and is stated so.")
                return ["Power", "E", ["Multiply", "ImaginaryI", "Pi", t[2]]]
            return t
        self.R = rewrite(self.R, f)

    def is_integer_term(self, t) -> bool:
        return isinstance(t, int) or t == ["Multiply", "m", ["Power", 2, -1]] or (
            isinstance(t, str) and any(s[1] == t for c in self.cs for s in walk(c) if isinstance(s, list)
                                       and s[0] in ("IntegerQ", "IGtQ", "ILtQ") and len(s) > 1)) or (
            isinstance(t, list) and t[0] == "IntPart")

    def written_twice(self):
        """If over MatchQ: forms with the same value."""
        def f(t):
            if isinstance(t, list) and t[0] == "If" and len(t) == 4 and isinstance(t[1], list) \
                    and t[1][0] == "MatchQ":
                self.note("forms: RUBI writes the unevaluated integral with cot, coth, or tanh (or sec, sech, "
                          "or csch) if e has the term Pi/2 or f the factor i. The four forms have the same value "
                          "by the identities for a shift by Pi/2 and for i z; the rule is stated with the form "
                          "for all other e and f.")
                return t[3]
            return t
        self.R = rewrite(self.R, f)
