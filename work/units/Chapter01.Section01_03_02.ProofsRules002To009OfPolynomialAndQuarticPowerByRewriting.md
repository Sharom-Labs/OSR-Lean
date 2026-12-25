# Chapter01.Section01_03_02.ProofsRules002To009OfPolynomialAndQuarticPowerByRewriting: 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p

File: `OSR/Rubi/Chapter01/Section01_03_02/ProofsRules002To009OfPolynomialAndQuarticPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.3.2 #15 `rubi01_03_02Rule015XOverSqrtQuarticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule015XOverSqrtQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule015XOverSqrtQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.2.3.3 #25, `OSR.Rubi.rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRule025BinomialOverTrinomialExpansion` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[e., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, e}, x], EqQ[Add[Multiply[71, Power[c, 2]], Multiply[100, a, e]], 0], EqQ[Add[Multiply[1152, Power[c, 3]], Multiply[-1, 125, Power[b, 2], e]], 0]}
result:     With[{Set[Px, Add[Multiply[1, Power[320, -1], Add[Multiply[33, Power[b, 2], c], Multiply[6, a, Power[c, 2]], Multiply[40, Power[a, 2], e]]], Multiply[-1, 22, Power[5, -1], a, c, e, Power[x, 2]], Multiply[22, Power[15, -1], b, c, e, Power[x, 3]], Multiply[1, Power[4, -1], e, Add[Multiply[5, Power[c, 2]], Multiply[4, a, e]], Power[x, 4]], Multiply[4, Power[3, -1], b, Power[e, 2], Power[x, 5]], Multiply[2, c, Power[e, 2], Power[x, 6]], Multiply[Power[e, 3], Power[x, 8]]]]}, Multiply[1, Power[Multiply[8, Rt[e, 2]], -1], Log[Add[Px, Multiply[Star[Multiply[1, Power[Multiply[8, Rt[e, 2], x], -1]], D[Px, x]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]], Multiply[e, Power[x, 4]]]]]]]]]
```

### 1.3.2 #14 `rubi01_03_02Rule014PolynomialPowerSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule014PolynomialPowerSubstitution_holds_real_integer_exponents`, `rubi01_03_02Rule014PolynomialPowerSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.3.1 #9, `OSR.Rubi.rubi01_03_01Rule009PolynomialPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_03_01.ProofsPolynomialReductions` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[P4_, p_], x_symbol]
conditions: {FreeQ[p, x], PolyQ[P4, x, 4], IntegerQ[Multiply[2, p]], Not[IGtQ[p, 0]]}
result:     With[{Set[a, Coeff[P4, x, 0]], Set[b, Coeff[P4, x, 1]], Set[c, Coeff[P4, x, 2]], Set[d, Coeff[P4, x, 3]], Set[e, Coeff[P4, x, 4]]}, Condition[Star[Multiply[-16, Power[a, 2]], Subst[Int[Multiply[1, Power[Power[Add[b, Multiply[-1, 4, a, x]], 2], -1], Power[Multiply[a, Add[Multiply[-3, Power[b, 4]], Multiply[16, a, Power[b, 2], c], Multiply[-1, 64, Power[a, 2], b, d], Multiply[256, Power[a, 3], e], Multiply[-1, 32, Power[a, 2], Add[Multiply[3, Power[b, 2]], Multiply[-1, 8, a, c]], Power[x, 2]], Multiply[256, Power[a, 4], Power[x, 4]]], Power[Power[Add[b, Multiply[-1, 4, a, x]], 4], -1]], p]], x], x, Add[Multiply[b, Power[Multiply[4, a], -1]], Multiply[1, Power[x, -1]]]]], And[And[NeQ[a, 0], NeQ[b, 0]], EqQ[Add[Power[b, 3], Multiply[-1, 4, a, b, c], Multiply[8, Power[a, 2], d]], 0]]]]
```
