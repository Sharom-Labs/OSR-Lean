# Chapter07.Section07_03_07.ProofsRules027To034ByReduction: 7.3.7 Miscellaneous inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_07/ProofsRules027To034ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.7 #27 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule027ArctanhOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_real`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #31, `OSR.Rubi.rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #27 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule027ArctanhOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule027ArctanhOfLinearInTanhReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #31, `OSR.Rubi.rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #28 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule028ArccothOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_real`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #32, `OSR.Rubi.rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #28 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule028ArccothOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule028ArccothOfLinearInTanhReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #32, `OSR.Rubi.rubi07_03_07Rule032ArccothOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #29 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule029ArctanhOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_real`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #33, `OSR.Rubi.rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #29 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule029ArctanhOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule029ArctanhOfLinearInCothReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #33, `OSR.Rubi.rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #30 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule030ArccothOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_real`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #34, `OSR.Rubi.rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #30 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule030ArccothOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule030ArccothOfLinearInCothReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #34, `OSR.Rubi.rubi07_03_07Rule034ArccothOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```
