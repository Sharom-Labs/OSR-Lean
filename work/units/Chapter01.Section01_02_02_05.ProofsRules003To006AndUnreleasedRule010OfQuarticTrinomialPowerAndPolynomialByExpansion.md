# Chapter01.Section01_02_02_05.ProofsRules003To006AndUnreleasedRule010OfQuarticTrinomialPowerAndPolynomialByExpansion: 1.2.2.5 P(x) (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_05/ProofsRules003To006AndUnreleasedRule010OfQuarticTrinomialPowerAndPolynomialByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.5 #4 `rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_02_02_05Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.3.4 #11, `OSR.Rubi.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_03_04.ProofsQuotientBySquareRoot` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], PolyQ[Px, Power[x, 2]], EqQ[Expon[Px, x], 4]}
result:     With[{Set[d, Coeff[Px, x, 0]], Set[e, Coeff[Px, x, 2]], Set[f, Coeff[Px, x, 4]]}, Condition[Multiply[d, x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[a, -1]], And[EqQ[Add[Multiply[a, e], Multiply[-1, b, d, Add[Multiply[2, p], 3]]], 0], EqQ[Add[Multiply[a, f], Multiply[-1, c, d, Add[Multiply[4, p], 5]]], 0]]]]
```

### 1.2.2.5 #5 `rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_02_02_05Rule005PolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.2.2.7 #2, `OSR.Rubi.rubi01_02_02_07Rule002QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsPolynomialReductions` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], PolyQ[Px, Power[x, 2]], EqQ[Expon[Px, x], 6]}
result:     With[{Set[d, Coeff[Px, x, 0]], Set[e, Coeff[Px, x, 2]], Set[f, Coeff[Px, x, 4]], Set[g, Coeff[Px, x, 6]]}, Condition[Multiply[x, Add[Multiply[3, a, d], Multiply[Add[Multiply[a, e], Multiply[-1, b, d, Add[Multiply[2, p], 3]]], Power[x, 2]]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[3, Power[a, 2]], -1]], And[EqQ[Add[Multiply[3, Power[a, 2], g], Multiply[-1, c, Add[Multiply[4, p], 7], Add[Multiply[a, e], Multiply[-1, b, d, Add[Multiply[2, p], 3]]]]], 0], EqQ[Add[Multiply[3, Power[a, 2], f], Multiply[-1, 3, a, c, d, Add[Multiply[4, p], 5]], Multiply[-1, b, Add[Multiply[2, p], 5], Add[Multiply[a, e], Multiply[-1, b, d, Add[Multiply[2, p], 3]]]]], 0]]]]
```
