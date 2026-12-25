# Chapter01.Section01_02_01_05.ProofsRules034To058OfLinearByExpansion: 1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_05/ProofsRules034To058OfLinearByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 1.2.1.5 #54 `rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting_holds_real_integer_exponents`, `rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.5 #54, `OSR.Rubi.rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules034To058OfLinearByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Power[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[d., Multiply[e., x_], Multiply[f., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Multiply[c, e], Multiply[-1, b, f]], 0], EqQ[Add[Multiply[Power[c, 2], d], Multiply[-1, f, Add[Power[b, 2], Multiply[-1, 3, a, c]]]], 0], EqQ[Add[Multiply[Power[c, 2], Power[g, 2]], Multiply[-1, b, c, g, h], Multiply[-1, 2, Power[b, 2], Power[h, 2]], Multiply[9, a, c, Power[h, 2]]], 0], Not[GtQ[Add[Multiply[4, a], Multiply[-1, Power[b, 2], Power[c, -1]]], 0]]}
result:     With[{Set[q, Multiply[-1, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]]}, Star[Multiply[Power[Multiply[q, Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Multiply[1, Power[3, -1]]], Power[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]], -1]], Int[Multiply[Add[g, Multiply[h, x]], Power[Multiply[Power[Add[Multiply[q, a], Multiply[b, q, x], Multiply[c, q, Power[x, 2]]], Multiply[1, Power[3, -1]]], Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]]], -1]], x]]]
```

### 1.2.1.5 #52 `rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting_holds_real_integer_exponents`, `rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.5 #52, `OSR.Rubi.rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules034To058OfLinearByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Power[Multiply[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Sqrt[Add[d_, Multiply[f., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, f, g, h}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[s, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]], Set[t, Rt[Multiply[-4, d, f], 2]]}, Star[Multiply[Sqrt[Add[b, s, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, s], x]]], Sqrt[Add[t, Multiply[2, f, x]]], Sqrt[Add[Multiply[2, d], Multiply[t, x]]], Power[Multiply[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Sqrt[Add[d, Multiply[f, Power[x, 2]]]]], -1]], Int[Multiply[Add[g, Multiply[h, x]], Power[Multiply[Sqrt[Add[b, s, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, s], x]]], Sqrt[Add[t, Multiply[2, f, x]]], Sqrt[Add[Multiply[2, d], Multiply[t, x]]]], -1]], x]]]
```

### 1.2.1.5 #51 `rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting_holds_real_integer_exponents`, `rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.5 #51, `OSR.Rubi.rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules034To058OfLinearByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Power[Multiply[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Sqrt[Add[d_, Multiply[e., x_], Multiply[f., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Power[e, 2], Multiply[-1, 4, d, f]], 0]}
result:     With[{Set[s, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]], Set[t, Rt[Add[Power[e, 2], Multiply[-1, 4, d, f]], 2]]}, Star[Multiply[Sqrt[Add[b, s, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, s], x]]], Sqrt[Add[e, t, Multiply[2, f, x]]], Sqrt[Add[Multiply[2, d], Multiply[Add[e, t], x]]], Power[Multiply[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Sqrt[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]]]], -1]], Int[Multiply[Add[g, Multiply[h, x]], Power[Multiply[Sqrt[Add[b, s, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, s], x]]], Sqrt[Add[e, t, Multiply[2, f, x]]], Sqrt[Add[Multiply[2, d], Multiply[Add[e, t], x]]]], -1]], x]]]
```

### 1.2.1.5 #53 `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.7 #13, `OSR.Rubi.rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules013To015AndUnreleasedRules031To032` (similarity 0.79).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Power[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[d., Multiply[e., x_], Multiply[f., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Multiply[c, e], Multiply[-1, b, f]], 0], EqQ[Add[Multiply[Power[c, 2], d], Multiply[-1, f, Add[Power[b, 2], Multiply[-1, 3, a, c]]]], 0], EqQ[Add[Multiply[Power[c, 2], Power[g, 2]], Multiply[-1, b, c, g, h], Multiply[-1, 2, Power[b, 2], Power[h, 2]], Multiply[9, a, c, Power[h, 2]]], 0], GtQ[Multiply[-9, c, Power[h, 2], Power[Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], 2], -1]], 0]}
result:     With[{Set[q, Power[Multiply[-9, c, Power[h, 2], Power[Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], 2], -1]], Multiply[1, Power[3, -1]]]]}, Add[Multiply[Sqrt[3], h, q, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, Power[2, Multiply[2, Power[3, -1]]], Power[Add[1, Multiply[-1, 3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[1, Multiply[3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[f, -1]], Multiply[h, q, Log[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]]], Power[Multiply[2, f], -1]], Multiply[-1, 3, h, q, Log[Add[Power[Add[1, Multiply[-1, 3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[2, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[1, Multiply[3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, f], -1]]]]
```
