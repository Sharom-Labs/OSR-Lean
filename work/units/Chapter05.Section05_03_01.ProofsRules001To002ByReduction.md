# Chapter05.Section05_03_01.ProofsRules001To002ByReduction: 5.3.1 (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_01/ProofsRules001To002ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.1 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #46, `OSR.Rubi.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.74).

```
pattern:    Int[Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n.]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], IGtQ[p, 0], Or[EqQ[n, 1], EqQ[p, 1]]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], p]], Star[Multiply[b, c, n, p], Int[Multiply[Power[x, n], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```

### 5.3.1 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #39, `OSR.Rubi.rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.74).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n.]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], IGtQ[p, 0], Or[EqQ[n, 1], EqQ[p, 1]]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], p]], Multiply[-1, Star[Multiply[b, c, n, p], Int[Multiply[Power[x, n], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.1 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction_holds_real`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.73).

```
pattern:    Int[Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n.]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], IGtQ[p, 0], Or[EqQ[n, 1], EqQ[p, 1]]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], p]], Multiply[-1, Star[Multiply[b, c, n, p], Int[Multiply[Power[x, n], Power[Add[a, Multiply[b, Atan[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.1 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction`. Current proof: `OSR.Rubi.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction_holds_real`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.71).

```
pattern:    Int[Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n.]]]]], p.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], IGtQ[p, 0], Or[EqQ[n, 1], EqQ[p, 1]]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], p]], Star[Multiply[b, c, n, p], Int[Multiply[Power[x, n], Power[Add[a, Multiply[b, Acot[Multiply[c, Power[x, n]]]]], Add[p, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```
