# Chapter07.Section07_03_03.ProofsRules001To002OfLinearByReduction: 7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p

File: `OSR/Rubi/Chapter07/Section07_03_03/ProofsRules001To002OfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 7.3.3 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[e, -1]], Star[Multiply[b, c, p, Power[e, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.3 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[e, -1]], Star[Multiply[b, c, p, Power[e, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.3 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[e, -1]], Star[Multiply[b, c, p, Power[e, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```
