"""State and helpers shared by the further Rubi readings."""

from __future__ import annotations

from rubi_restated import RESTATED, term
from rubi_shapes import (DROPPED, DROPPED_NEGATIVE, Shapes, heads, infix, name, names, replace, rewrite,
                         times, walk)

# The heads these readings add to the generator's table: symbol -> (constant, module, domains).
HEADS = {
    f"osr1#{s}": (f"OSR.Heads.{s}", "OSR.Heads.Comparison", ("real", "complex"))
    for s in ("agree", "apart", "above", "differentiable", "piecewiseLinear")}
HEADS["osr1#defined_near"] = ("OSR.Heads.definedNear", "OSR.Heads.DomainConditions", ("real", "complex"))
HEADS["osr1#open_domain"] = ("OSR.Heads.openDomain", "OSR.Heads.DomainConditions", ("real", "complex"))
HEADS["osr1#nonconstant"] = ("OSR.Heads.nonconstant", "OSR.Heads.Nonconstant", ("real", "complex"))
HEADS["osr1#rewrites"] = ("OSR.Heads.rewrites", "OSR.Heads.Rewrites", ("real", "complex"))
HEADS["osr1#binomial_sum"] = ("OSR.Heads.binomialSum", "OSR.Heads.BinomialSum", ("real", "complex"))
for suffix, head_name in (("quotient", "monomialQuotientHead"), ("remainder", "monomialRemainderHead")):
    HEADS[f"osr1#monomial_binomial_{suffix}"] = (
        f"OSR.Heads.{head_name}", "OSR.Heads.MonomialBinomialDivision", ("real", "complex"))
HEADS["osr1#multiple_angle_sum"] = ("OSR.Heads.multipleAngleSum", "OSR.Heads.MultipleAngleSums", ("real", "complex"))
HEADS["osr1#multiple_angle_product_sum"] = (
    "OSR.Heads.multipleAngleProductSum", "OSR.Heads.MultipleAngleSums", ("real", "complex"))
HEADS["combinat1#binomial"] = ("OSR.Heads.binomial", "OSR.Heads.Binomial", ("real", "complex"))
# The conditions on functions of x that become predicate heads.
PREDICATES = {"AgreeQ": "osr1#agree", "ApartQ": "osr1#apart", "AboveQ": "osr1#above", "StatedAboveQ": "osr1#above",
              "DifferentiableQ": "osr1#differentiable", "PiecewiseLinearQ": "osr1#piecewiseLinear",
              "RewritesQ": "osr1#rewrites", "DefinedNearQ": "osr1#defined_near", "OpenDomainQ": "osr1#open_domain", "NonconstantQ": "osr1#nonconstant"}

# Tests that the identity of a rule does not need.
TESTS = {"PerfectSquareQ", "AtomQ", "ProductQ", "FractionalPowerFactorQ", "MonomialQ", "QuadraticProductQ",
         "PowerOfLinearQ", "PowerOfLinearMatchQ", "GeneralizedBinomialQ", "GeneralizedBinomialMatchQ",
         "PseudoBinomialPairQ", "SumQ", "IntegralFreeQ"}
# RUBI's programs that return their argument written differently: program -> its value.
VALUES = {
    "PolynomialDivide": lambda u, v, *_: ["Multiply", u, ["Power", v, -1]],
    "RationalFunctionExpand": lambda u, *_: u, "FunctionExpand": lambda u: u,
    "NormalizePowerOfLinear": lambda u, *_: u, "NormalizePseudoBinomial": lambda u, *_: u,
    "NormalizeIntegrand": lambda u, *_: u,
    "ExpandTrigExpand": lambda u, F, v, m, n, *_: ["Multiply", u, ["Power", [F, ["Multiply", n, v]], m]],
}
# RUBI's rules whose FreeQ test leaves out an exponent: rule -> the exponent.
NOT_FREE = {"4.5.9 #25": "p", "4.5.9 #26": "p", "3.4 #33": "q", "3.4 #38": "q", "5.3.2 #23": "m",
            "5.3.2 #24": "m", "1.1.2.9 #154": "p", "1.2.1.3 #8": "p", "1.2.1.3 #153": "p", "1.2.3.4 #89": "q",
            "9.2 #16": "n"}
# RUBI's rules whose result names a symbol u that the pattern does not bind.
STRAY_FACTOR = {"4.1.9 #3", "4.1.9 #4", "4.5.9 #3", "4.5.9 #4"}
# Rules whose test MemberQ[{…}, x] names x where the function F is meant.
MEMBER_OF_X = {"8.4 #27", "8.5 #27"}
# Conditions that come from an earlier rule, which takes the other instances.
_GCD = ("EqQ[GCD[m + 1, n], 1]", "earlier rule: RUBI tries {0} first, and it takes the instances where m + 1 "
        "and n have a common divisor; so the statement has the condition gcd(m + 1, n) = 1, which makes m "
        "even (the rule takes (-1)^(m/2) and is wrong for an odd m).")
EARLIER = {k: (_GCD[0], _GCD[1].format(first)) for k, first in (
    ("1.1.3.2 #114", "1.1.3.2 #87"), ("1.1.3.2 #115", "1.1.3.2 #87"),
    ("1.1.3.2 #37*", "1.1.3.2 #17"), ("1.1.3.2 #38*", "1.1.3.2 #17"))}
# Rules whose formula holds with any square or cube root r/s (or r) of the term, whatever its sign: rule ->
# the one of r and s that the formula needs to be nonzero ("": none).
ANY_ROOT = {f"{s} #{n}": c for s, c, ns in (
    ("1.1.1.2", "r", (34, 35, 36, 37)), ("1.1.3.1", "r", (53, 54, 56)), ("1.1.3.1", "s", (57, 58)),
    ("1.1.3.1", "r", ("8*", "9*", "10*", "11*", 67, 68, 69, 70)), ("1.1.3.2", "s", (89, 90, 93)),
    ("1.1.3.2", "r", (92, 94, 95)), ("1.1.3.7", "s", (21, 22)), ("1.1.3.7", "r", (39, 41)),
    ("1.2.1.1", "r", (16,)), ("1.4.3", "r", (58, 59, 60, 61)), ("6.7.9", "", (5, 6))) for n in ns}
# Those that hold for any two constants r and s, whether r/s is the root or not.
ANY_CONSTANTS = {"1.1.3.1 #53", "1.1.3.2 #89", "1.1.3.2 #94", "1.1.3.2 #95", "1.1.3.7 #39", "1.1.3.7 #41"}
# Constants RUBI's With binds and tests with FreeQ: rule -> [(wildcard, its value)], the constants, the test.
_LINES = "(a + b*x)*(c + d*x)"
CONSTANTS = {
    "3.2.3 #17": ([("v", "1 + g*(a + b*x)/(c + d*x)"), ("u", f"h/({_LINES})")], ["g", "h"]),
    "3.2.3 #18": ([("v", f"k/({_LINES})")], ["k"]),
    "3.2.3 #19": ([("v", "g*(a + b*x)/(c + d*x)"), ("u", f"h/({_LINES})")], ["g", "h"]),
    "9.3 #26": ([("u", "k*(w*D[v, x] + v*D[w, x])")], ["k"]),
    **dict.fromkeys(("9.3 #27", "9.3 #28"), ([("u", "k*(p*w*D[v, x] + q*v*D[w, x])")], ["k"])),
    **dict.fromkeys(("9.3 #29", "9.3 #30", "9.3 #31", "9.3 #32"),
                    ([("u", "k*(p*w*D[v, x] - q*v*D[w, x])")], ["k"]))}
# RUBI's locals for those constants, as the flattened result has them.
EXPONENTS = set("mnpqrs")  # RUBI's names for exponents: a wildcard so called is a number
_SIMPLIFY = {"Simplify", "FullSimplify"}


def plain(t):
    """t without RUBI's Simplify, which leaves the value unchanged."""
    return rewrite(t, lambda s: s[1] if isinstance(s, list) and s[0] in _SIMPLIFY and len(s) == 2 else s)


def index_of(t) -> set:
    """The summation indices of t."""
    return {s[2][1] for s in walk(t) if isinstance(s, list) and s[0] == "Sum" and len(s) == 3
            and isinstance(s[2], list) and len(s[2]) > 1}


def sets(t) -> list:
    return [s for s in walk(t) if isinstance(s, list) and s[0] == "Set" and len(s) == 3]


class ReadingTools(Shapes):
    def __init__(self, P, constraints, R, x, unsupported, key):
        self.key = key
        self.restated = RESTATED.get(key)
        if self.restated:
            pattern, conditions, result, note = self.restated
            P, R = ["Int", term(pattern), P[2]], term(result)
            constraints = [["FreeQ", ["List"], x]] + [term(c) for c in conditions]
        super().__init__(P, constraints, R, x, unsupported)
        if self.restated:
            self.notes.append("restated: " + note)
            own = {h for t in [P, R, *constraints] for h in heads(t) if len(h) == 1 and h.islower()}
            self.functions |= own
        self.pattern = P  # as RUBI has it: a reading may write a wildcard inside another one's value
        self.differentiated = {n for s in walk(P) if isinstance(s, list) and s[0] == "D" for n in names(s[1])}

    # -------------------------------------------------------------- tools

    def freeq(self) -> set:
        return {n for c in self.cs if isinstance(c, list) and c[0] == "FreeQ" and isinstance(c[1], (str, list))
                and (isinstance(c[1], str) or c[1][0] == "List") for n in names(["List", c[1]])}

    def wildcard(self, v) -> bool:
        if not isinstance(v, str):
            return False
        atoms = {s for s in walk(self.pattern) if isinstance(s, str) and name(s) == v}
        return atoms <= {v + "_", v + ".", v + "_."} and bool(atoms) and v not in self.freeq()

    def parameter(self, wanted: str, *conditions) -> str:
        """A new constant of the pattern; `conditions` are functions of it."""
        v = self.fresh(wanted)
        self.cs.append(["FreeQ", ["List", v], self.x])
        self.cs += [c(v) for c in conditions]
        return v

    def constant(self, wanted: str, of, *conditions) -> list:
        """A constant that depends on the parameters of the terms `of` (of the rule, if they have none);
        of the leading coefficient of `of`, a polynomial, if the rule has no parameters."""
        pattern = names(self.P) - self.functions - {self.x}
        own = [n for n in dict.fromkeys(name(s) for s in walk(of) if isinstance(s, str))
               if n in pattern and not self.function_wildcard(n)]
        own = own or [n for n in dict.fromkeys(name(s) for s in walk(self.P) if isinstance(s, str))
                      if n in pattern and not self.function_wildcard(n)]
        if not own:
            if ["PolyQ", of, self.x] not in self.cs:
                raise ValueError(f"no parameters for a constant: {self.key}")
            own = [["Coeff", of, self.x, ["Expon", of, self.x]]]
        v = self.fresh(wanted)
        self.witnesses.add(v)
        self.cs += [c([v, *own]) for c in conditions]
        return [v, *own]

    def function_wildcard(self, v) -> bool:
        """v is a wildcard that may depend on x: no FreeQ, and no numeric condition on it."""
        if not self.wildcard(v) or v in self.freeq() or v in EXPONENTS:
            return False
        if any(c[0] in ("LinearQ", "QuadraticQ") and v in names(["List", c[1]]) for c in self.cs):
            return True
        numeric = {"IntegerQ", "IntegersQ", "IGtQ", "ILtQ", "GtQ", "LtQ", "GeQ", "LeQ", "FractionQ", "RationalQ"}
        return not any(isinstance(s, list) and s[0] in numeric and v in names(["List", *s[1:]])
                       for c in self.cs for s in walk(c) if not self.binds(s))

    @staticmethod
    def binds(t) -> bool:
        return bool(heads(t) & {"Expon", "Coeff", "D"})

    def moving(self, t) -> bool:
        """t depends on x."""
        def seen(s):
            if isinstance(s, list) and s[0] in ("Expon", "Coeff"):
                return False
            if isinstance(s, list):
                return name(s[0]) in self.functions or any(seen(a) for a in s[1:])
            return isinstance(s, str) and (name(s) == self.x or name(s) in self.functions
                                           or self.function_wildcard(name(s)))
        return seen(t)

    def everywhere(self, f):
        self.P = rewrite(self.P, f)
        self.result(f)

    def note(self, text: str):
        if text not in self.notes:
            self.notes.append(text)
