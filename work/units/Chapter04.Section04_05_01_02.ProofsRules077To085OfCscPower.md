# Chapter04.Section04_05_01_02.ProofsRules077To085OfCscPower: 4.5.1.2 (d sec)^n (a+b sec)^m

File: `OSR/Rubi/Chapter04/Section04_05_01_02/ProofsRules077To085OfCscPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.5.1.2 #82 `rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_real_integer_exponents`, `rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #80, `OSR.Rubi.rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules077To085OfCscPower` (similarity 0.95).
- Finding: independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LtQ[-1, m, 2], LtQ[1, n, 3], NeQ[Add[m, n, Multiply[-1, 1]], 0], Or[IntegerQ[n], IntegersQ[Multiply[2, m], Multiply[2, n]]]}
result:     Add[Multiply[-1, Power[d, 2], Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, 2]]], Power[Multiply[f, Add[m, n, Multiply[-1, 1]]], -1]], Star[Multiply[Power[d, 2], Power[Multiply[b, Add[m, n, Multiply[-1, 1]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, 2]]], Simp[Add[Multiply[a, b, Add[n, Multiply[-1, 2]]], Multiply[Power[b, 2], Add[m, n, Multiply[-1, 2]], Csc[Add[e, Multiply[f, x]]]], Multiply[a, b, m, Power[Csc[Add[e, Multiply[f, x]]], 2]]], x]], x]]]
```

### 4.5.1.2 #81 `rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_real_integer_exponents`, `rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #58, `OSR.Rubi.rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction` (similarity 0.92).
- Finding: independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LtQ[0, m, 2], LtQ[0, n, 3], NeQ[Add[m, n, Multiply[-1, 1]], 0], Or[IntegerQ[m], IntegersQ[Multiply[2, m], Multiply[2, n]]]}
result:     Add[Multiply[-1, b, d, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[f, Add[m, n, Multiply[-1, 1]]], -1]], Star[Multiply[d, Power[Add[m, n, Multiply[-1, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 2]]], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, 1]]], Simp[Add[Multiply[a, b, Add[n, Multiply[-1, 1]]], Multiply[Add[Multiply[Power[b, 2], Add[m, n, Multiply[-1, 2]]], Multiply[Power[a, 2], Add[m, n, Multiply[-1, 1]]]], Csc[Add[e, Multiply[f, x]]]], Multiply[a, b, Add[Multiply[2, m], n, Multiply[-1, 2]], Power[Csc[Add[e, Multiply[f, x]]], 2]]], x]], x]]]
```
