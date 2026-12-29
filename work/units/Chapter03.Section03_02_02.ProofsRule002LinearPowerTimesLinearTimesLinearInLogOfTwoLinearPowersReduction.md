# Chapter03.Section03_02_02.ProofsRule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction: 3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_02/ProofsRule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.2.2 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction`. Current proof: `OSR.Rubi.rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `NeQ[m, -2]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.2 #20, `OSR.Rubi.rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules019To022OfCosPower` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Add[h., Multiply[i., x_]], Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, m, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0], IGtQ[m, -2]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], Add[m, 1]], Add[h, Multiply[i, x]], Add[A, Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]], Power[Multiply[g, Add[m, 2]], -1]], Star[Multiply[i, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, d, Add[m, 2]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Add[A, Multiply[-1, B, n], Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]]], x]]]
```

### 3.2.2 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction`. Current proof: `OSR.Rubi.rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReduction_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `NeQ[m, -2]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #12, `OSR.Rubi.rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules012To013WithPowersOfBinomial` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Add[h., Multiply[i., x_]], Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, m, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0], IGtQ[m, -2]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], Add[m, 1]], Add[h, Multiply[i, x]], Add[A, Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]], Power[Multiply[g, Add[m, 2]], -1]], Star[Multiply[i, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, d, Add[m, 2]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Add[A, Multiply[-1, B, n], Multiply[B, Log[Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Power[Add[c, Multiply[d, x]], n], -1]]]]]], x]]]
```
