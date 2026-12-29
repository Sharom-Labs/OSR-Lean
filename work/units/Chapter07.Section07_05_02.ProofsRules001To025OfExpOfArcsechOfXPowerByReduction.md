# Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction: 7.5.2 Miscellaneous inverse hyperbolic secant

File: `OSR/Rubi/Chapter07/Section07_05_02/ProofsRules001To025OfExpOfArcsechOfXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.5.2 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction`. Current proof: `OSR.Rubi.rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_real`.
- Review: `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.76).

```
pattern:    Int[Power[E, Asech[Multiply[a., Power[x_, p_]]]], x_symbol]
Rubi tests: {FreeQ[{a, p}, x]}
result:     Add[Multiply[x, Power[E, Asech[Multiply[a, Power[x, p]]]]], Star[Multiply[p, Power[a, -1]], Int[Multiply[1, Power[Power[x, p], -1]], x]], Star[Multiply[p, Sqrt[Add[1, Multiply[a, Power[x, p]]]], Power[a, -1], Sqrt[Multiply[1, Power[Add[1, Multiply[a, Power[x, p]]], -1]]]], Int[Multiply[1, Power[Multiply[Power[x, p], Sqrt[Add[1, Multiply[a, Power[x, p]]]], Sqrt[Add[1, Multiply[-1, a, Power[x, p]]]]], -1]], x]]]
```

### 7.5.2 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction`. Current proof: `OSR.Rubi.rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_complex`.
- Review: `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.76).

```
pattern:    Int[Power[E, Asech[Multiply[a., Power[x_, p_]]]], x_symbol]
Rubi tests: {FreeQ[{a, p}, x]}
result:     Add[Multiply[x, Power[E, Asech[Multiply[a, Power[x, p]]]]], Star[Multiply[p, Power[a, -1]], Int[Multiply[1, Power[Power[x, p], -1]], x]], Star[Multiply[p, Sqrt[Add[1, Multiply[a, Power[x, p]]]], Power[a, -1], Sqrt[Multiply[1, Power[Add[1, Multiply[a, Power[x, p]]], -1]]]], Int[Multiply[1, Power[Multiply[Power[x, p], Sqrt[Add[1, Multiply[a, Power[x, p]]]], Sqrt[Add[1, Multiply[-1, a, Power[x, p]]]]], -1]], x]]]
```

### 7.5.2 #25 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction`. Current proof: `OSR.Rubi.rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Asech[Multiply[a., Power[x_, p.]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, p}, x], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[E, Asech[Multiply[a, Power[x, p]]]], Power[Add[m, 1], -1]], Star[Multiply[p, Power[Multiply[a, Add[m, 1]], -1]], Int[Power[x, Add[m, Multiply[-1, p]]], x]], Star[Multiply[p, Sqrt[Add[1, Multiply[a, Power[x, p]]]], Power[Multiply[a, Add[m, 1]], -1], Sqrt[Multiply[1, Power[Add[1, Multiply[a, Power[x, p]]], -1]]]], Int[Multiply[Power[x, Add[m, Multiply[-1, p]]], Power[Multiply[Sqrt[Add[1, Multiply[a, Power[x, p]]]], Sqrt[Add[1, Multiply[-1, a, Power[x, p]]]]], -1]], x]]]
```

### 7.5.2 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction`. Current proof: `OSR.Rubi.rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Asech[Multiply[a., Power[x_, p.]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, p}, x], NeQ[m, -1]}
result:     Add[Multiply[Power[x, Add[m, 1]], Power[E, Asech[Multiply[a, Power[x, p]]]], Power[Add[m, 1], -1]], Star[Multiply[p, Power[Multiply[a, Add[m, 1]], -1]], Int[Power[x, Add[m, Multiply[-1, p]]], x]], Star[Multiply[p, Sqrt[Add[1, Multiply[a, Power[x, p]]]], Power[Multiply[a, Add[m, 1]], -1], Sqrt[Multiply[1, Power[Add[1, Multiply[a, Power[x, p]]], -1]]]], Int[Multiply[Power[x, Add[m, Multiply[-1, p]]], Power[Multiply[Sqrt[Add[1, Multiply[a, Power[x, p]]]], Sqrt[Add[1, Multiply[-1, a, Power[x, p]]]]], -1]], x]]]
```
