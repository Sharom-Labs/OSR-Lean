# Chapter05.Section05_03_07.ProofsRules029To044ByReduction: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules029To044ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 5.3.7 #41 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #63, `OSR.Rubi.rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], Multiply[-1, d], Multiply[Add[1, Multiply[ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]], Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], d, Multiply[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #42 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #63, `OSR.Rubi.rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], Multiply[-1, d], Multiply[Add[1, Multiply[ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], d, Multiply[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #43 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #65, `OSR.Rubi.rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], d, Multiply[-1, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d], Multiply[-1, Add[1, Multiply[-1, ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #44 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #65, `OSR.Rubi.rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], d, Multiply[-1, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]], Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d], Multiply[-1, Add[1, Multiply[-1, ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule033ArctanOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule033ArctanOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #55, `OSR.Rubi.rubi07_03_07Rule055ArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.94).

```
pattern:    Int[Atan[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], d]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], Multiply[-1, d], Multiply[Add[1, Multiply[ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]], Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], d, Multiply[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #34 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule034ArccotOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule034ArccotOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #55, `OSR.Rubi.rubi07_03_07Rule055ArctanhOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.94).

```
pattern:    Int[Acot[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], d]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], Multiply[-1, d], Multiply[Add[1, Multiply[ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], d, Multiply[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #35 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule035ArctanOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule035ArctanOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #57, `OSR.Rubi.rubi07_03_07Rule057ArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.94).

```
pattern:    Int[Atan[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], d, Multiply[-1, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], d]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d], Multiply[-1, Add[1, Multiply[-1, ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #36 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule036ArccotOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule036ArccotOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #57, `OSR.Rubi.rubi07_03_07Rule057ArctanhOfLinearInCotReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules051To066ByReduction` (similarity 0.94).

```
pattern:    Int[Acot[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[b, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[ImaginaryI, c], d, Multiply[-1, Add[1, Multiply[ImaginaryI, c], Multiply[-1, d]], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]], Star[Multiply[b, Add[1, Multiply[-1, ImaginaryI, c], d]], Int[Multiply[x, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]], Power[Add[1, Multiply[-1, ImaginaryI, c], Multiply[-1, d], Multiply[-1, Add[1, Multiply[-1, ImaginaryI, c], d], Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #39 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.1.2 #26, `OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules026To028OfPowerOfLinearInCscAndCscPowerByReduction` (similarity 0.72).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs d ≠ 0 as well; integration.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #38 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #37 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #18, `OSR.Rubi.rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[ImaginaryI, b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule030ArccotOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule030ArccotOfLinearInTanReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.62).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Acot[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule032ArccotOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule032ArccotOfLinearInCotReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.62).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Acot[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]
```

### 5.3.7 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule029ArctanOfLinearInTanReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule029ArctanOfLinearInTanReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.6).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Atan[Add[c., Multiply[d., Tan[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Tan[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[ImaginaryI, d], Multiply[c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule031ArctanOfLinearInCotReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule031ArctanOfLinearInCotReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.6).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Atan[Add[c., Multiply[d., Cot[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, ImaginaryI, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Cot[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[ImaginaryI, b], Int[Multiply[x, Power[Add[c, Multiply[-1, ImaginaryI, d], Multiply[-1, c, Power[E, Add[Multiply[2, ImaginaryI, a], Multiply[2, ImaginaryI, b, x]]]]], -1]], x]]]]
```
