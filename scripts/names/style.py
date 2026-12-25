"""Mathlib's capitalization, for names that we give.

- Theorems and lemmas: `snake_case`; a definition named inside one is written in lowerCamelCase
  (`hasDerivAt_sin`, not `HasDerivAt_sin` and not `has_deriv_at_sin`).
- Types, structures, classes, and definitions whose value is a proposition or a type: `PascalCase`.
- Other definitions: `lowerCamelCase`.
- Namespaces, files, and folders: `PascalCase`; a namespace may also be the name of a declaration.

An underscore between two digits joins the parts of a section number (`rubi01_01_01_02`) and is allowed
everywhere.
"""
from __future__ import annotations

import re

# Names of Mathlib's definitions, as theorem names write them.  `check_names.lean` asks Lean instead.
MATHLIB = set("""
aestronglyMeasurable algebraMap analyticAt analyticOn analyticOnNhd antitoneOn apply_ite aroots ascPochhammer
bernoulliFun bilinForm codiscrete coeFn compContinuousLinearMap concaveOn contDiff contDiffAt contDiffOn continuousAt
continuousLinearMap continuousOn continuousWithinAt convexOn derivWithin descPochhammer deriv differentiableAt
differentiableOn differentiableWithinAt divByMonic eventuallyEq evalFrom fderiv finsetProd finsetSum gammaIntegral
hasDerivAt hasDerivAtFilter hasDerivWithinAt hasFDerivAt hasFDerivWithinAt hasProd hasStrictDerivAt hasStrictFDerivAt
hasSum injOn intCast intervalIntegral intervalIntegrable integrableOn isBigO isBigOWith isBounded isClosed isClosedMap
isCompact isConnected isEquivalent isInt isIntegral isLittleO isLocalHomeomorph isMonicOfDegree isOpen isOpenMap
isPreconnected isRoot isTheta isUnit iteratedDeriv leadingCoeff leftInverse logDeriv mapsTo meromorphicAt modByMonic
monotoneOn notMem natAbs natCast natDegree nhdsGT nhdsLT nhdsNE nhdsSet nhdsWithin nnnorm normSq ofInt ofNat ofReal
ordinaryHypergeometric ratCast realPart rightInverse sInf sSup setOf slitPlane smulRight strictAnti strictAntiOn strictMono
strictMonoOn summable surjOn toComplex toFinset toInt toList toMultiset toNat toReal toString uniqueDiffOn uniqueDiffWithinAt
zeroLocus eval₂ intValue? toInt? exprValue iInf iSup rpowIntegrand arctanSeries logTaylor
""".split())
known: set[str] = set()
WORDS = {"antideriv": "antiderivative", "expon": "exponent", "coeffs": "coefficients", "defd": "defined", "subst": "substitution",
         "substs": "substitutions", "nonconst": "nonconstant", "cst": "constant", "frac": "fraction", "arg": "argument",
         "args": "arguments", "cond": "condition", "conds": "conditions", "quad": "quadratic", "lin": "linear", "rec": "recurrence",
         "interp": "interpretation", "num": "numerator", "den": "denominator", "denom": "denominator", "recip": "reciprocal",
         "disc": "discriminant", "aux": "auxiliary", "thm": "theorem", "diff": "difference", "prod": "product",
         "quot": "quotient", "rad": "radicand", "det": "determinant"}
DIGITS = re.compile(r"(?<=\d)_(?=\d)")


def camel(name: str) -> str:
    """The name of a definition as a theorem name writes it: `HasDerivAt` -> `hasDerivAt`, `LEFoo` -> `leFoo`."""
    m = re.match(r"[A-Z]+(?=[A-Z][a-z]|$|\d|')|[A-Z]", name)
    return m.group().lower() + name[m.end():] if m else name


def styled_theorem(name: str) -> str:
    out = []
    for part in name.split("_"):
        if part in WORDS:
            part = WORDS[part]
        elif re.search(r"[A-Z]", part) and part not in known and part not in MATHLIB:
            c = camel(part)
            part = c if c in known or c in MATHLIB else "_".join(
                w.lower() for w in re.findall(r"[A-Z]?[^A-Z]+|[A-Z]+(?![a-z])", part))
        out.append(part)
    return "_".join(p for p in out if p)


def _joined(name: str) -> str:
    parts = [p for p in name.split("_") if p]
    out = parts[0] if parts else name
    for p in parts[1:]:
        out += ("_" if out[-1].isdigit() and p[0].isdigit() else "") + p[:1].upper() + p[1:]
    return out


def styled_type(name: str) -> str:
    name = _joined(name)
    return name[:1].upper() + name[1:]


def styled_value(name: str) -> str:
    return camel(_joined(name))


# Mathlib gives these values a capital, and theorem names keep it: `mem_Ioo`, `mul_I`.
AS_WRITTEN = set("I Ioo Ioc Ico Icc Ioi Ici Iio Iic".split())


def constants(names) -> set[str]:
    """How theorem names write the definitions with these last parts, for `problem`."""
    return {camel(DIGITS.sub("", n)) for n in names} | MATHLIB | AS_WRITTEN


def problem(kind: str, name: str, constants) -> str | None:
    """What is wrong with the last part of a name, or None.  `kind`: theorem, type, value, or space;
    `constants`: what the function `constants` gives."""
    plain = DIGITS.sub("", name)
    if re.search(r"[^\w'?!]|«", plain):
        return "has a character that a name should not have"
    if kind == "theorem":
        for part in plain.split("_"):
            if not part.strip("'"):
                return "has an empty part"
            if re.search(r"[A-Z]", part) and part.rstrip("'") not in constants and part not in constants:
                return (f"`{part}` is not the name of a definition in lowerCamelCase: the name of a theorem is snake_case, and "
                        "only the names of definitions in it have capitals")
        return None
    if "_" in plain:
        return "has an underscore, which only the names of theorems have"
    if kind in ("type", "space") and not plain[:1].isupper():
        return "should start with a capital: it is " + ("a type or a proposition" if kind == "type" else "a namespace, a file, or a folder")
    if kind == "value" and plain[:1].isupper():
        return "should start with a small letter: it is neither a type nor a proposition"
    return None
