# Chapter01.Section01_02_01_09.ProofsRules001To017OfPolynomialByRewriting: 1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_09/ProofsRules001To017OfPolynomialByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.9 #6 `rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.9 #6, `OSR.Rubi.rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_09.ProofsAbsoluteValues` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.], Power[Add[d., Multiply[f., Power[x_, 2]]], q.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, f, p, q}, x], PolyQ[Px, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, x]], Multiply[2, FracPart[p]]]], -1]], Int[Multiply[Power[Add[b, Multiply[2, c, x]], Multiply[2, p]], Power[Add[d, Multiply[f, Power[x, 2]]], q]], x]]
```

### 1.2.1.9 #5 `rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting_holds_complex_integer_exponents`, `rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.9 #5, `OSR.Rubi.rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_09.ProofsAbsoluteValues` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.], Power[Add[d., Multiply[e., x_], Multiply[f., Power[x_, 2]]], q.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, p, q}, x], PolyQ[Px, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, x]], Multiply[2, FracPart[p]]]], -1]], Int[Multiply[Power[Add[b, Multiply[2, c, x]], Multiply[2, p]], Power[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]], q]], x]]
```
