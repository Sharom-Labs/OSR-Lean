# Chapter05.Section05_03_02.ProofsRules001To012: 5.3.2 (d x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_02/ProofsRules001To012.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.2 #12 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting`. Current proof: `OSR.Rubi.rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Power[x, m], Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]]], p]], x], x]
```

### 5.3.2 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting`. Current proof: `OSR.Rubi.rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #1, `OSR.Rubi.rubi05_03_02Rule001LinearInArctanOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules001To012` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0], IntegerQ[m]}
result:     Int[ExpandIntegrand[Multiply[Power[x, m], Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[2, -1]]], p]], x], x]
```
