# Chapter01.Section01_03_03.ProofsSexticPower: 1.3.3 P(x)^p

File: `OSR/Rubi/Chapter01/Section01_03_03/ProofsSexticPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.3.3 #19 `rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting_holds_real_integer_exponents`, `rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.3.3 #19, `OSR.Rubi.rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors_holds_complex` in `OSR.Rubi.Chapter01.Section01_03_03.ProofsSexticQuadratics` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Q6_, p_]], x_symbol]
conditions: {ILtQ[p, 0], PolyQ[Q6, x, 6], EqQ[Coeff[Q6, x, 1], 0], EqQ[Coeff[Q6, x, 5], 0], RationalFunctionQ[u, x]}
result:     With[{Set[a, Coeff[Q6, x, 0]], Set[b, Coeff[Q6, x, 2]], Set[c, Coeff[Q6, x, 3]], Set[d, Coeff[Q6, x, 4]], Set[e, Coeff[Q6, x, 6]]}, Condition[Star[Multiply[1, Power[Multiply[Power[3, Multiply[3, p]], Power[a, Multiply[2, p]]], -1]], Int[ExpandIntegrand[Multiply[u, Power[Add[Multiply[3, a], Multiply[3, Power[Rt[a, 3], 2], Rt[c, 3], x], Multiply[b, Power[x, 2]]], p], Power[Add[Multiply[3, a], Multiply[-1, 3, Power[-1, Multiply[1, Power[3, -1]]], Power[Rt[a, 3], 2], Rt[c, 3], x], Multiply[b, Power[x, 2]]], p], Power[Add[Multiply[3, a], Multiply[3, Power[-1, Multiply[2, Power[3, -1]]], Power[Rt[a, 3], 2], Rt[c, 3], x], Multiply[b, Power[x, 2]]], p]], x], x]], And[EqQ[Add[Power[b, 2], Multiply[-1, 3, a, d]], 0], EqQ[Add[Power[b, 3], Multiply[-1, 27, Power[a, 2], e]], 0]]]]
```
