# Chapter01.Section01_04_03.ProofsRules056To059OfPolynomialAndCubicBinomialPowerByRewriting: 1.4.3 Miscellaneous algebraic functions

File: `OSR/Rubi/Chapter01/Section01_04_03/ProofsRules056To059OfPolynomialAndCubicBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.4.3 #57 `rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #57, `OSR.Rubi.rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules056To059OfPolynomialAndCubicBinomialPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px., Power[Add[c_, Multiply[d., x_]], q_], Power[Add[a_, Multiply[b., Power[x_, 3]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, p}, x], PolyQ[Px, x], ILtQ[q, 0], RationalQ[p], EqQ[Denominator[p], 3]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[Power[c, 3], Multiply[Power[d, 3], Power[x, 3]]], q], Power[Add[a, Multiply[b, Power[x, 3]]], p]], Multiply[Px, Power[Power[Add[Power[c, 2], Multiply[-1, c, d, x], Multiply[Power[d, 2], Power[x, 2]]], q], -1]], x], x]
```

### 1.4.3 #56 `rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #56, `OSR.Rubi.rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules056To059OfPolynomialAndCubicBinomialPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Px_, Power[Add[c_, Multiply[d., x_]], q_], Power[Add[a_, Multiply[b., Power[x_, 3]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, p}, x], PolyQ[Px, x], ILtQ[q, 0], IntegerQ[m], RationalQ[p], EqQ[Denominator[p], 3]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[Power[c, 3], Multiply[Power[d, 3], Power[x, 3]]], q], Power[Add[a, Multiply[b, Power[x, 3]]], p]], Multiply[Power[x, m], Px, Power[Power[Add[Power[c, 2], Multiply[-1, c, d, x], Multiply[Power[d, 2], Power[x, 2]]], q], -1]], x], x]
```

### 1.4.3 #33 `rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion_holds_complex_integer_exponents`, `rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 2 residual integral(s).
- Closest proved rule: 1.4.3 #11, `OSR.Rubi.rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Sqrt[Add[Multiply[b., Power[x_, 2]], Sqrt[Add[a_, Multiply[e., Power[x_, 4]]]]]], Power[Sqrt[Add[a_, Multiply[e., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m}, x], EqQ[e, Power[b, 2]], GtQ[a, 0]}
result:     Add[Star[Multiply[Add[1, Multiply[-1, ImaginaryI]], Power[2, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Sqrt[Add[Sqrt[a], Multiply[-1, ImaginaryI, b, Power[x, 2]]]], -1]], x]], Star[Multiply[Add[1, ImaginaryI], Power[2, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Sqrt[Add[Sqrt[a], Multiply[ImaginaryI, b, Power[x, 2]]]], -1]], x]]]
```
