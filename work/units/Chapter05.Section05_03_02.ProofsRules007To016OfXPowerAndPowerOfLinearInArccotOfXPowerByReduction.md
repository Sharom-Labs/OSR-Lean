# Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction: 5.3.2 (d x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_02/ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.2 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n}, x], IGtQ[p, 0], Or[EqQ[p, 1], And[EqQ[n, 1], IntegerQ[m]]], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], p], Power[Add[m, 1], -1]], Star[Multiply[b, c, n, p, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```

### 5.3.2 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.66).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n}, x], IGtQ[p, 0], Or[EqQ[p, 1], And[EqQ[n, 1], IntegerQ[m]]], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], p], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[b, c, n, p, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.2 #8 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (similarity 0.42).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n}, x], IGtQ[p, 0], Or[EqQ[p, 1], And[EqQ[n, 1], IntegerQ[m]]], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], p], Power[Add[m, 1], -1]], Star[Multiply[b, c, n, p, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```

### 5.3.2 #7 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #16, `OSR.Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules007To016OfXPowerAndPowerOfLinearInArccotOfXPowerByReduction` (similarity 0.41).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n}, x], IGtQ[p, 0], Or[EqQ[p, 1], And[EqQ[n, 1], IntegerQ[m]]], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], p], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[b, c, n, p, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```
