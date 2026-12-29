# Chapter07.Section07_03_07.ProofsRules051To066ByReduction: 7.3.7 Miscellaneous inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_07/ProofsRules051To066ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.7 #59 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #63, `OSR.Rubi.rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #60 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #64, `OSR.Rubi.rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #61 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #65, `OSR.Rubi.rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #62 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #66, `OSR.Rubi.rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #51 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule051ArctanhOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule051ArctanhOfLinearInTanReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #55, `OSR.Rubi.rubi07_03_07Rule055ArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #52 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule052ArccothOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule052ArccothOfLinearInTanReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #56, `OSR.Rubi.rubi07_03_07Rule056ArccothOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #53 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule053ArctanhOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule053ArctanhOfLinearInCotReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #57, `OSR.Rubi.rubi07_03_07Rule057ArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Atanh[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[x, Atanh[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 7.3.7 #54 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule054ArccothOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule054ArccothOfLinearInCotReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #58, `OSR.Rubi.rubi07_03_07Rule058ArccothOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (same family).

```
pattern:    Int[Acoth[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], 1]}
result:     Add[Multiply[x, Acoth[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```
