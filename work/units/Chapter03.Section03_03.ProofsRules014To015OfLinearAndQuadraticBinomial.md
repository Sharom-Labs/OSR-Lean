# Chapter03.Section03_03.ProofsRules014To015OfLinearAndQuadraticBinomial: 3.3 u (a+b log(c (d+e x)^n))^p

File: `OSR/Rubi/Chapter03/Section03_03/ProofsRules014To015OfLinearAndQuadraticBinomial.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.3 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_real_integer_exponents`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0), .gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The condition on c/(2 d) can't be weaker: over ℝ, both logarithms need c/(2 d) > 0. Over ℂ, the result needs ln(c/(d + e x)) = ln(c/(2 d)) + ln(2 d/(d + e x)). The quotient 2 d/(d + e x) takes every value except 0, so if c/(2 d) is not positive, the two sides differ by 2 π i on an open set of x.
- Closest exact range: 3.3 #54, `OSR.Rubi.rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_real` in `OSR.Rubi.Chapter03.Section03_03.ProofsRule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion` (similarity 0.73).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d_, Multiply[e., x_]], -1]]]]], Power[Add[f_, Multiply[g., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[e, 2], f], Multiply[Power[d, 2], g]], 0], GtQ[Multiply[c, Power[Multiply[2, d], -1]], 0]}
result:     Add[Star[Add[a, Multiply[b, Log[Multiply[c, Power[Multiply[2, d], -1]]]]], Int[Multiply[1, Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]], Star[b, Int[Multiply[Log[Multiply[2, d, Power[Add[d, Multiply[e, x]], -1]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]]
```

### 3.3 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_complex_integer_exponents`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0), .gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The condition on c/(2 d) can't be weaker: over ℝ, both logarithms need c/(2 d) > 0. Over ℂ, the result needs ln(c/(d + e x)) = ln(c/(2 d)) + ln(2 d/(d + e x)). The quotient 2 d/(d + e x) takes every value except 0, so if c/(2 d) is not positive, the two sides differ by 2 π i on an open set of x.
- Closest exact range: 3.3 #54, `OSR.Rubi.rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter03.Section03_03.ProofsRule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion` (similarity 0.73).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[Add[d_, Multiply[e., x_]], -1]]]]], Power[Add[f_, Multiply[g., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[e, 2], f], Multiply[Power[d, 2], g]], 0], GtQ[Multiply[c, Power[Multiply[2, d], -1]], 0]}
result:     Add[Star[Add[a, Multiply[b, Log[Multiply[c, Power[Multiply[2, d], -1]]]]], Int[Multiply[1, Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]], Star[b, Int[Multiply[Log[Multiply[2, d, Power[Add[d, Multiply[e, x]], -1]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]]
```
