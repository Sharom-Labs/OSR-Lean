# Chapter03.Section03_02_01.ProofsRules012To013OfLinearByReduction: 3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_01/ProofsRules012To013OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.2.1 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.3 #54, `OSR.Rubi.rubi03_03Rule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion_holds_complex` in `OSR.Rubi.Chapter03.Section03_03.ProofsRule054TwoFactorsOfLinearInLogOfLinearPowerOverXExpansion` (similarity 0.8).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Add[Multiply[Log[Add[f, Multiply[g, x]]], Add[A, Multiply[B, Log[Multiply[e, Power[Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]], n]]]]], Power[g, -1]], Multiply[-1, Star[Multiply[b, B, n, Power[g, -1]], Int[Multiply[Log[Add[f, Multiply[g, x]]], Power[Add[a, Multiply[b, x]], -1]], x]]], Star[Multiply[B, d, n, Power[g, -1]], Int[Multiply[Log[Add[f, Multiply[g, x]]], Power[Add[c, Multiply[d, x]], -1]], x]]]
```

### 3.2.1 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.78).

```
pattern:    Int[Multiply[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], Power[Add[f., Multiply[g., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Add[Multiply[Log[Add[f, Multiply[g, x]]], Add[A, Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]], Power[g, -1]], Multiply[-1, Star[Multiply[b, B, n, Power[g, -1]], Int[Multiply[Log[Add[f, Multiply[g, x]]], Power[Add[a, Multiply[b, x]], -1]], x]]], Star[Multiply[B, d, n, Power[g, -1]], Int[Multiply[Log[Add[f, Multiply[g, x]]], Power[Add[c, Multiply[d, x]], -1]], x]]]
```
