# Chapter03.Section03_01_03.ProofsRules006To016ByReduction: 3.1.3 (d+e x^r)^q (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_03/ProofsRules006To016ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 3.1.3 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.88).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[p, 0]}
result:     Add[Multiply[Log[Add[1, Multiply[e, x, Power[d, -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], p], Power[e, -1]], Multiply[-1, Star[Multiply[b, n, p, Power[e, -1]], Int[Multiply[Log[Add[1, Multiply[e, x, Power[d, -1]]]], Power[Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[x, -1]], x]]]]
```

### 3.1.3 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule006LinearInLogOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule006LinearInLogOverLinearReduction_holds_complex`.
- Review: `GtQ[Multiply[-1, c, d, Power[e, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #94, `OSR.Rubi.rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., x_]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], GtQ[Multiply[-1, c, d, Power[e, -1]], 0]}
result:     Add[Multiply[Add[a, Multiply[b, Log[Multiply[-1, c, d, Power[e, -1]]]]], Log[Add[d, Multiply[e, x]]], Power[e, -1]], Star[b, Int[Multiply[Log[Multiply[-1, e, x, Power[d, -1]]], Power[Add[d, Multiply[e, x]], -1]], x]]]
```
