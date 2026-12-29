"""Read moving parameters and explicit functions of the integration variable."""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

from .context import CONSTANTS, plain, sets

class MovingFunctions:
    # -------------------------------------------------------------- functions of x

    def bound_wildcards(self):
        """EqQ[v, y] between wildcards: v is y."""
        for c in list(self.cs):
            if c[0] == "EqQ" and len(c) == 3 and all(isinstance(a, str) and self.function_wildcard(a)
                                                     for a in c[1:]) and c[1] != c[2]:
                self.cs.remove(c)
                self.bind(c[1], c[2])
                self.cs = [[d[0], ["List", *dict.fromkeys(d[1][1:])], *d[2:]] if d[0] in (
                    "LinearQ", "QuadraticQ") and isinstance(d[1], list) and d[1][0] == "List" else d
                    for d in self.cs]
                self.note(f"equal terms: RUBI's {infix(c)} says that the two terms are equal; {c[1]} is stated as "
                          f"{c[2]}.")

    def polylog_argument(self):
        """5.3.4 #117–124, 7.3.1 #137–144: EqQ[u^2 - g^2, 0] and a result with PolyLog of u."""
        if "PolyLog" in heads(self.R) and any(c[0] == "EqQ" and c[2] == 0 and "u" in names(["List", c[1]])
                                              for c in self.cs) and self.function_wildcard("u"):
            self.cs.append(["DifferentiableQ", "u"])
            self.note("derivative: the result has PolyLog of u, whose derivative needs that of u; the statement "
                      "has the condition that u is differentiable where it is defined "
                      "(osr1#differentiable). RUBI leaves it to the terms that can occur as u.")

    def constant_difference(self):
        """FreeQ[v - w, x]: v = w + k."""
        for c in list(self.cs):
            if c[0] == "FreeQ" and isinstance(c[1], list) and c[1][0] == "Add" and len(c[1]) == 3 \
                    and isinstance(c[1][1], str) and c[1][2] == ["Multiply", -1, c[1][2][2]]:
                v, w = c[1][1], c[1][2][2]
                self.cs = [d for d in self.cs if d not in (c, ["NeQ", w, v], ["NeQ", v, w])]
                k = self.parameter("k", lambda z: ["NeQ", z, 0])
                self.result(lambda z: k if z == c[1] else z)
                self.bind(v, ["Add", w, k])
                self.note(f"constant difference: RUBI's {infix(c)} and NeQ[{w}, {v}] say that {v} is {w} and a "
                          f"constant that is not 0; {v} is stated as {w} + {k}, with a new parameter {k} ≠ 0.")

    def constants(self):
        """The rules of CONSTANTS: a constant that With computes and FreeQ tests."""
        if self.key not in CONSTANTS:
            return
        bound, constants = CONSTANTS[self.key]
        locals_ = {n: e for n, e in ((s[1], s[2]) for s in sets(self.R))}
        old = {}
        for wanted, (local, e) in zip(constants, locals_.items()):
            old[local] = self.fresh(wanted) if wanted in names(self.P) else wanted
            self.used.add(old[local])
        test = next(t[2] for t in walk(self.R) if isinstance(t, list) and t[0] == "Condition")
        if test[0] != "FreeQ":
            raise ValueError(f"CONSTANTS: {self.key}")
        body = next(t[1] for t in walk(self.R) if isinstance(t, list) and t[0] == "Condition")
        self.R = rewrite(body, lambda t: old.get(t, t) if isinstance(t, str) else t)
        new = dict(zip(constants, old.values()))
        for v, text in bound:
            self.bind(v, rewrite(term(text), lambda t: new.get(t, t) if isinstance(t, str) else t))
        ks = list(new.values())
        self.cs += [["FreeQ", ["List", *ks], self.x], *(["NeQ", k, 0] for k in ks)]
        self.note("constant quotient: RUBI computes " + " and ".join(
            f"{n} = {infix(plain(e))}" for n, e in locals_.items()) + " and asks that it is free of x. "
            + " and ".join(f"{v} is stated as {infix(rewrite(term(s), lambda t: new.get(t, t) if isinstance(t, str) else t))}"
                           for v, s in bound) + f", with {' and '.join(ks)} ≠ 0 as new "
            f"parameter{'s' if len(ks) > 1 else ''} (RUBI's pattern does not match with 0). As general as RUBI's "
            "rule where both sides are defined.")

    def derivative_divides(self):
        """q = DerivativeDivides[y, u, x]: u = q y'."""
        inert = lambda t: t[1] if isinstance(t, list) and t[0] == "ActivateTrig" else t  # noqa: E731
        if "DerivativeDivides" not in heads(self.R):
            return
        self.R = rewrite(self.R, inert)
        self.cs = [rewrite(c, inert) for c in self.cs]
        found = {repr(t): t for t in walk(self.R) if isinstance(t, list) and t[0] == "DerivativeDivides"}
        t = next(iter(found.values()))
        parts = t[2][1:] if isinstance(t[2], list) and t[2][0] == "Multiply" else [t[2]]
        w = next((a for a in parts if self.function_wildcard(a)), None)
        if w is None or len(found) != 1:
            self.fail("DerivativeDivides", "DerivativeDivides of a term without a wildcard")
        q = self.parameter("q", lambda v: ["NeQ", v, 0])
        self.result(lambda z: q if z == t else z)
        self.cs = [c for c in self.cs if c != ["Not", ["FalseQ", q]]]
        value = times(q, ["D", t[1], self.x], *(["Power", a, -1] for a in parts if a != w))
        self.bind(w, value)
        self.note(f"derivative: RUBI's {infix(t)} is the constant q with {infix(t[2])} = q D[{infix(t[1])}, x], if "
                  f"there is one. {w} is stated as {infix(value)}, with q ≠ 0 as a new parameter. As general as "
                  "RUBI's test, which finds only some of these constants.")

    def divides(self):
        """r = Divides[y^m, v^m, x]: v^m = r y^m."""
        for t in [t for t in walk(self.R) if isinstance(t, list) and t[0] == "Divides"][:1]:
            r = self.parameter("r", lambda v: ["NeQ", v, 0])
            self.result(lambda z: r if z == t else z)
            self.cs = [c for c in self.cs if c != ["Not", ["FalseQ", r]]]
            v, m = t[2][1], t[2][2]
            self.P = rewrite(self.P, lambda z: ["Multiply", r, t[1]] if isinstance(z, list) and z[0] == "Power"
                             and name(str(z[1])) == v and name(str(z[2])) == m else z)
            self.note(f"constant quotient: RUBI's {infix(t)} is the constant r with {infix(t[2])} = r {infix(t[1])}; "
                      f"{infix(t[2])} is stated so, with r ≠ 0 as a new parameter.")

    def named_functions(self):
        """Wildcards that stand for a function: F_ with a test of its name."""
        hs = {h for h in heads(self.P) if h.endswith("_")}
        if not hs:
            return
        own = {name(h): h for h in hs}
        fixed, any_function = {}, {}
        for c in list(self.cs):
            tests = [d for d in (c[1:] if c[0] == "Or" else [c]) if isinstance(d, list)]
            f = next((s for d in tests for s in d[1:] if isinstance(s, str) and s in own), None)
            if f is None or c[0] == "FreeQ":
                continue
            values = [d[2] for d in tests if d[0] == "EqQ"]
            if c[0] == "Or" and len({v.lower() for v in values}) == 1 and len(values) == len(tests):
                fixed[f] = next(v for v in values if v[0].isupper())
            elif c[0] in ("TrigQ", "HyperbolicQ", "InertTrigQ", "MemberQ", "Or"):
                any_function[f] = c
            else:
                self.fail(c[0], f"the test {infix(c)} on a function")
            self.cs.remove(c)
        for f in own:
            if f not in fixed:
                any_function.setdefault(f, None)
        self.cs = [["FreeQ", ["List", *(v for v in c[1][1:] if v not in own)], c[2]]
                   if c[0] == "FreeQ" and isinstance(c[1], list) and c[1][0] == "List" else c for c in self.cs]

        def f(t):
            if not (isinstance(t, list) and isinstance(t[0], str) and name(t[0]) in own):
                return t
            return [fixed.get(name(t[0]), name(t[0])), *t[1:]]
        self.everywhere(f)
        self.functions |= set(any_function)
        for v, g in fixed.items():
            self.note(f"function: RUBI's {v} is {g} (or its inert copy); stated with {g}.")
        for v, c in any_function.items():
            self.note(f"function: RUBI's {v} stands for " + (f"a function with {infix(c)}" if c else "any function")
                      + f"; it is stated as a function metavariable {v}"
                      + (", for every function. More general than RUBI's rule, whose identity does not depend on "
                         "the function. A counterexample refutes the rule as RUBI applies it only if its function "
                         "passes RUBI's test." if c else "."))

    def rational_functions(self):
        for c in list(self.cs):
            if c[0] != "RationalFunctionQ" or len(c) != 3:
                continue
            self.cs.remove(c)
            if c[1] == ["Multiply", ["D", "u", self.x], ["Power", "u", -1]]:
                self.cs.append(["DifferentiableQ", "u"])
                self.note("derivative: RUBI asks that D[u, x]/u is a rational function. The identity needs only "
                          "that u is differentiable where it is defined (osr1#differentiable), and is stated so. "
                          "More general than RUBI's rule.")
                continue
            if not self.wildcard(c[1]):
                self.fail("RationalFunctionQ", "RationalFunctionQ of a term that is not a wildcard")
            p, q = self.fresh("P"), self.fresh("Q")
            self.functions |= {p, q}
            self.bind(c[1], ["Multiply", [p, self.x], ["Power", [q, self.x], -1]])
            self.cs += [["PolyQ", [p, self.x], self.x], ["PolyQ", [q, self.x], self.x]]
            self.note(f"rational function: RUBI's {infix(c)} says that {c[1]} is a quotient of two polynomials; it is "
                      f"stated as {p}[x]/{q}[x], {p} and {q} being function metavariables with the condition "
                      "rubi1#PolyQ. As general as RUBI's test.")

    def derived_factor(self):
        """2.3 #105: z = v y/(Log[F] D[u, x]) and D[z, x] = w y."""
        if self.key != "2.3 #105":
            return
        c = next(c for c in self.cs if c[0] == "EqQ")
        self.cs.remove(c)
        z = c[1]
        self.bind("w", ["Multiply", z, ["Power", "y", -1]])
        self.note(f"derivative: RUBI asks that {infix(plain(c))}; w is stated as the left side divided by y. As "
                  "general as RUBI's rule where y is not 0.")

    def proportional(self, a, b, degree: int) -> list:
        """a/b is free of x, for two polynomials of this degree."""
        def coefficient(t, k):
            if isinstance(t, str):
                return ["Coefficient", t, self.x, k]
            if t[0] != "Add" or len(t) != 3 or t[2][0] != "Multiply" or t[2][2] != self.x:
                self.fail("EqQ", "a quotient of terms that are not linear")
            return t[1] if k == 0 else t[2][1]
        return [["EqQ", ["Multiply", coefficient(a, i), coefficient(b, j)],
                 ["Multiply", coefficient(a, j), coefficient(b, i)]]
                for i in range(degree) for j in range(i + 1, degree + 1)]

    def linear_pairs(self):
        for c in list(self.cs):
            if c[0] == "LinearPairQ":
                _, u, v, x = c
                self.cs.remove(c)
                self.cs += [["LinearQ", ["List", u, v], x], *self.proportional(u, v, 1)]
                self.note(f"proportional terms: RUBI's {infix(c)} says that {u} and {v} are linear and that their "
                          f"quotient is free of x; stated as {u}0 {v}1 = {u}1 {v}0 for their coefficients.")
            elif c[0] == "EqQ" and c[2] == 0 and isinstance(d := plain(c[1]), list) and d[0] == "D" \
                    and isinstance(d[1], list) and d[1][0] == "Multiply" and len(d[1]) == 3 \
                    and isinstance(d[1][2], list) and d[1][2][0] == "Power" and d[1][2][2] == -1:
                a, b, x = d[1][1], d[1][2][1], d[2]
                self.cs.remove(c)
                self.cs += self.proportional(a, b, 2 if any(d[0] == "QuadraticQ" for d in self.cs) else 1)
                self.note(f"proportional terms: RUBI's {infix(plain(c))} says that the quotient is free of x; stated "
                          "for the coefficients: those of the one term are proportional to those of the other.")

    def piecewise_linear(self):
        if not any(c[0] == "PiecewiseLinearQ" for c in self.cs):
            return
        self.R, self.cs = plain(self.R), [plain(c) for c in self.cs]
        out = []
        for c in self.cs:
            if c[0] == "PiecewiseLinearQ":
                out += [[c[0], u, c[-1]] for u in c[1:-1]]
                self.note(f"piecewise linear: RUBI's {infix(c)} says that the derivative is free of x, as for "
                          "ArcTanh[Tanh[a + b x]]. It is stated as osr1#piecewiseLinear: one constant, not 0, is the "
                          "derivative wherever the term is defined nearby. As general as RUBI's test, whose "
                          "terms contain x.")
            elif c[0] == "NeQ" and c[2] == 0 and self.moving(c[1]):
                a, b = c[1][1], ["Multiply", *c[1][2][2:]]
                out.append(["ApartQ", a, b])
                self.note(f"correction: RUBI's {infix(c)} asks that the difference, which is piecewise "
                          "constant, is not 0 as a term. RUBI's result divides by it and is wrong on an interval "
                          "where it is 0 (as for ArcTanh[Tanh[x]] and x); so the statement asks that the two "
                          "terms differ wherever they are defined (osr1#apart).")
            elif c[0] in ("PosQ", "NegQ") and self.moving(c[1]):
                out.append(["AboveQ", *((c[1], 0) if c[0] == "PosQ" else (0, c[1]))])
                self.note(f"sign: RUBI's {infix(c)} on a term that is piecewise constant is stated as the sign of "
                          "its value wherever it is defined (osr1#above).")
            elif c[0] == "GtQ" and any(self.moving(t) for t in c[1:]):  # from data/condition-ranges.tsv
                out.append(["StatedAboveQ", *c[1:]])  # the condition is chosen: no undecided test
                self.note(f"sign: {infix(c)} for a term that is piecewise constant is stated as the sign of its value "
                          "wherever it is defined (osr1#above).")
            else:
                out.append(c)
        self.cs = out

    def quotient_of_linears(self):
        for c in list(self.cs):
            if c[0] != "QuotientOfLinearsQ":
                continue
            u = c[1]
            self.cs.remove(c)
            ps = [self.parameter(f"{u}{i}") for i in range(4)]
            parts = ["QuotientOfLinearsParts", u, self.x]
            self.result(lambda t: ps[t[2] - 1] if isinstance(t, list) and t[0] == "Part" and t[1] == parts else t)
            value = ["Multiply", ["Add", ps[0], ["Multiply", ps[1], self.x]],
                     ["Power", ["Add", ps[2], ["Multiply", ps[3], self.x]], -1]]
            self.bind(u, value)
            self.note(f"quotient: RUBI's {infix(c)} says that {u} is a quotient of two linear terms; it is stated as "
                      f"{infix(value)} with new parameters. More general than RUBI's test.")
