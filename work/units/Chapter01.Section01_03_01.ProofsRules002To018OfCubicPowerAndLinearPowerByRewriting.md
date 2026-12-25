# Chapter01.Section01_03_01.ProofsRules002To018OfCubicPowerAndLinearPowerByRewriting: 1.3.1 u (a+b x+c x^2+d x^3)^p

File: `OSR/Rubi/Chapter01/Section01_03_01/ProofsRules002To018OfCubicPowerAndLinearPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.3.1 #5 `rubi01_03_01Rule005CubicPowerRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_01Rule005CubicPowerRewriting_holds_real_integer_exponents`, `rubi01_03_01Rule005CubicPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.4 #66, `OSR.Rubi.rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules053To077OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[d., Power[x_, 3]]], p_], x_symbol]
conditions: {FreeQ[{a, b, d, p}, x], NeQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0], Not[IntegerQ[p]]}
result:     With[{Set[r, Rt[Add[Multiply[-9, a, Power[d, 2]], Multiply[Sqrt[3], d, Sqrt[Add[Multiply[4, Power[b, 3], d], Multiply[27, Power[a, 2], Power[d, 2]]]]]], 3]]}, Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[d, Power[x, 3]]], p], Power[Multiply[Power[Simp[Add[Multiply[Power[18, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[3, r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]], Multiply[d, x]], x], p], Power[Simp[Add[Multiply[b, d, Power[3, -1]], Multiply[Power[12, Multiply[1, Power[3, -1]]], Power[b, 2], Power[d, 2], Power[Multiply[3, Power[r, 2]], -1]], Multiply[Power[r, 2], Power[Multiply[3, Power[12, Multiply[1, Power[3, -1]]]], -1]], Multiply[-1, d, Add[Multiply[Power[2, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[Power[3, Multiply[1, Power[3, -1]]], r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]]], x], Multiply[Power[d, 2], Power[x, 2]]], x], p]], -1]], Int[Multiply[Power[Simp[Add[Multiply[Power[18, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[3, r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]], Multiply[d, x]], x], p], Power[Simp[Add[Multiply[b, d, Power[3, -1]], Multiply[Power[12, Multiply[1, Power[3, -1]]], Power[b, 2], Power[d, 2], Power[Multiply[3, Power[r, 2]], -1]], Multiply[Power[r, 2], Power[Multiply[3, Power[12, Multiply[1, Power[3, -1]]]], -1]], Multiply[-1, d, Add[Multiply[Power[2, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[Power[3, Multiply[1, Power[3, -1]]], r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]]], x], Multiply[Power[d, 2], Power[x, 2]]], x], p]], x]]]
```

### 1.3.1 #16 `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_holds_real_integer_exponents`, `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.4 #66, `OSR.Rubi.rubi01_02_02_04Rule066XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules053To077OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a_, Multiply[b., x_], Multiply[d., Power[x_, 3]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, p}, x], NeQ[Add[Multiply[4, Power[b, 3]], Multiply[27, Power[a, 2], d]], 0], Not[IntegerQ[p]]}
result:     With[{Set[r, Rt[Add[Multiply[-9, a, Power[d, 2]], Multiply[Sqrt[3], d, Sqrt[Add[Multiply[4, Power[b, 3], d], Multiply[27, Power[a, 2], Power[d, 2]]]]]], 3]]}, Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[d, Power[x, 3]]], p], Power[Multiply[Power[Simp[Add[Multiply[Power[18, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[3, r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]], Multiply[d, x]], x], p], Power[Simp[Add[Multiply[b, d, Power[3, -1]], Multiply[Power[12, Multiply[1, Power[3, -1]]], Power[b, 2], Power[d, 2], Power[Multiply[3, Power[r, 2]], -1]], Multiply[Power[r, 2], Power[Multiply[3, Power[12, Multiply[1, Power[3, -1]]]], -1]], Multiply[-1, d, Add[Multiply[Power[2, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[Power[3, Multiply[1, Power[3, -1]]], r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]]], x], Multiply[Power[d, 2], Power[x, 2]]], x], p]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Simp[Add[Multiply[Power[18, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[3, r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]], Multiply[d, x]], x], p], Power[Simp[Add[Multiply[b, d, Power[3, -1]], Multiply[Power[12, Multiply[1, Power[3, -1]]], Power[b, 2], Power[d, 2], Power[Multiply[3, Power[r, 2]], -1]], Multiply[Power[r, 2], Power[Multiply[3, Power[12, Multiply[1, Power[3, -1]]]], -1]], Multiply[-1, d, Add[Multiply[Power[2, Multiply[1, Power[3, -1]]], b, d, Power[Multiply[Power[3, Multiply[1, Power[3, -1]]], r], -1]], Multiply[-1, r, Power[Power[18, Multiply[1, Power[3, -1]]], -1]]], x], Multiply[Power[d, 2], Power[x, 2]]], x], p]], x]]]
```
