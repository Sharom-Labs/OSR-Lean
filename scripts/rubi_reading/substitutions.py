"""Read power substitutions, wildcard substitutions and polynomial remainders."""

from __future__ import annotations

from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

class SubstitutionReadings:
    # -------------------------------------------------------------- polynomials with a negative power

    def generalized_remainder(self):
        """PolynomialQuotient and PolynomialRemainder of x^m P with m < 0."""
        def negative(t):
            """t has a factor with a negative integer exponent."""
            return isinstance(t, list) and t[0] == "Multiply" and any(
                isinstance(a, list) and a[0] == "Power" and isinstance(a[2], str) and any(
                    c[0] == "ILtQ" and a[2] in names(["List", c[1]]) for c in self.cs)
                for a in t[1:])
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "PolynomialRemainder"
                 and negative(t[1])}
        if not found:
            return
        if len(found) != 1:
            self.fail("PolynomialRemainder", "two different remainders")
        t, x = next(iter(found.values())), self.x
        used = sorted({s[3] for s in walk(self.R) if isinstance(s, list) and s[0] == "Coeff" and s[1] == t
                       and isinstance(s[3], int)})
        if used:
            cs = {k: self.constant(n, self.P) for k, n in zip(used, ("e", "f"))}
            self.R = rewrite(self.R, lambda s: cs[s[3]] if isinstance(s, list) and s[0] == "Coeff"
                             and s[1] == t else s)
            rest = ["Add", *(times(c, *([["Power", x, k] if k > 1 else x] if k else [])) for k, c in cs.items())]
            what = f"{infix(rest)} with any constants {' and '.join(c[0] for c in cs.values())}"
        else:
            r = self.fresh("S")
            self.functions.add(r)
            rest = [r, x]
            degree = t[2][-1][-1][-1] if t[2][0] == "Add" else 1
            self.cs += [["PolyQ", rest, x], ["Or", ["LtQ", ["Expon", rest, x], degree], ["ConstQ", rest]]]  # 0 has no degree
            self.R = replace(self.R, t, rest)
            what = f"any polynomial {r} that is constant or has a degree less than {infix(degree)}"
        self.R = rewrite(self.R, lambda s: ["Multiply", ["Add", s[1], ["Multiply", -1, rest]], ["Power", s[2], -1]]
                         if isinstance(s, list) and s[0] == "PolynomialQuotient" and s[1:] == t[1:] else s)
        self.note(f"remainder: {infix(t[1])} is not a polynomial, and Mathematica's PolynomialRemainder[E, M, x] and "
                  f"PolynomialQuotient[E, M, x] of it are a polynomial S and (E - S)/M. S is stated as {what}, and "
                  "the quotient as (E - S)/M. More general than RUBI's rule, whose S is the one that leaves no "
                  "factor of M in the denominator; the identity holds for all of them.")

    # -------------------------------------------------------------- integers

    def integers(self):
        """Floor, Mod, and Log[2, nn/n] of parameters."""
        def f(t):
            if isinstance(t, list) and t[0] == "Floor" and len(t) == 2:
                if repr(t) not in seen:
                    seen[repr(t)] = self.constant("k", t, lambda c: ["IntegerQ", c])
                    self.note(f"integer: RUBI's {infix(t)} is an integer; it is stated as any integer (a function "
                              "metavariable of its parameters). More general than RUBI's rule, whose identity "
                              "does not depend on the integer.")
                return seen[repr(t)]
            if isinstance(t, list) and t[0] == "Mod" and isinstance(t[2], str):
                if repr(t) not in seen:
                    m, n = t[1:]
                    seen[repr(t)] = self.constant(
                        "r", t, lambda c: ["IntegerQ", c], lambda c: ["GeQ", c, 0], lambda c: ["LtQ", c, n],
                        lambda c: ["IntegerQ", ["Multiply", ["Add", m, ["Multiply", -1, c]], ["Power", n, -1]]])
                    self.note(f"remainder: RUBI's {infix(t)} is stated as the integer r (a function metavariable of "
                              f"{m} and {n}) with 0 ≤ r < {n} and ({m} - r)/{n} an integer.")
                return seen[repr(t)]
            return t
        seen: dict[str, list] = {}
        self.R = rewrite(self.R, f)
        for c in list(self.cs):
            if c[0] == "IGtQ" and isinstance(c[1], list) and c[1][:2] == ["Log", 2] and c[2] == 0:
                self.cs.remove(c)
                j = self.constant("j", c[1], lambda v: ["IGtQ", v, 0])
                self.cs.append(["EqQ", "nn", ["Multiply", ["Power", 2, j], "n"]])
                self.note(f"power of 2: RUBI's {infix(c)} says that nn is 2^j n with an integer j > 0; stated so, j "
                          "being a function metavariable of n and nn.")

    # -------------------------------------------------------------- substitution for a power of x

    def other_variable(self):
        def f(t):
            if not (isinstance(t, list) and t[0] == "Subst" and isinstance(t[2], list) and t[2][0] == "Power"
                    and t[2][1] == self.x and isinstance(t[1], list) and t[1][0] == "Int"):
                return t
            h, e, g = t[1][1], t[2][2], t[3]
            if isinstance(e, list) and e[0] == "Power" and e[2] == -1 or (
                    isinstance(e, list) and e[:2] == ["Multiply", 1]):
                k = e[1] if e[0] == "Power" else e[2][1]
                inner = replace(h, self.x, ["Power", self.x, k])
                self.note(f"substitution: RUBI's Subst[∫H dx, {infix(t[2])}, g] writes the integral with "
                          f"z = {infix(t[2])} and puts g for z. With x = z^k it is stated as Subst[∫k z^(k - 1) "
                          "H(z^k) dz, z, g].")
                return ["Subst", ["Int", ["Multiply", k, ["Power", self.x, ["Add", k, -1]], inner], self.x],
                        self.x, g]
            y = ["Power", g, ["Power", e, -1]]
            front = ["Multiply", self.x, *(a for a in h[1:] if isinstance(a, list) and a[0] == "Power"
                                           and a[1] == ["Multiply", "d", self.x])] \
                if h[0] == "Multiply" else self.x
            self.note(f"substitution: RUBI's Subst[∫H dx, {infix(t[2])}, g] puts g for {infix(t[2])} in the integral "
                      f"and leaves the other x. The integral has the form p(x) G({infix(t[2])}) with "
                      f"p(x) = {infix(front)}; so the result is stated as p(x)/p(y) Φ(y) with y = g^(1/({infix(e)})), "
                      "Φ being the residual integral.")
            return ["Multiply", front, ["Power", replace(front, self.x, y), -1], ["Subst", t[1], self.x, y]]
        self.R = rewrite(self.R, f)

    # -------------------------------------------------------------- substitution in a wildcard

    def substituted_wildcards(self):
        """ReplaceAll[u, x -> t] and SubstPower[u, x, k] of a wildcard u: u as a function, at t."""
        found = set()

        def f(t):
            if isinstance(t, list) and t[0] == "SubstPower" and len(t) == 4:
                found.add(t[1])
                return [t[1], ["Power", self.x, t[3]]]
            if isinstance(t, list) and t[0] == "ReplaceAll" and isinstance(t[1], str) \
                    and isinstance(t[2], list) and t[2][:2] == ["Rule", self.x] and self.function_wildcard(t[1]) \
                    and not any(c[0] == "PolyQ" and c[1] == t[1] for c in self.cs):
                found.add(t[1])
                return [t[1], t[2][2]]
            return t
        self.R = rewrite(self.R, f)
        self.functions |= found
        for u in sorted(found):
            self.note(f"substitution: RUBI puts a term for x in {u}; {u} is stated as a function metavariable, "
                      "applied to that term.")
