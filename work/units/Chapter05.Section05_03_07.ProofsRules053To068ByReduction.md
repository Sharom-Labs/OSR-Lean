# Chapter05.Section05_03_07.ProofsRules053To068ByReduction: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules053To068ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 5.3.7 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #66 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #67 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #41, `OSR.Rubi.rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[-1, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[-1, Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #68 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #41, `OSR.Rubi.rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (similarity 0.96).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[-1, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[-1, Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #57 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule057ArctanOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule057ArctanOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #31, `OSR.Rubi.rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (similarity 0.94).

```
pattern:    Int[Atan[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #58 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule058ArccotOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule058ArccotOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #31, `OSR.Rubi.rubi07_03_07Rule031ArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (similarity 0.94).

```
pattern:    Int[Acot[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #59 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule059ArctanOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule059ArctanOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #33, `OSR.Rubi.rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (similarity 0.94).

```
pattern:    Int[Atan[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[-1, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[-1, Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #60 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule060ArccotOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule060ArccotOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #33, `OSR.Rubi.rubi07_03_07Rule033ArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules027To034ByReduction` (similarity 0.94).

```
pattern:    Int[Acot[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[Multiply[ImaginaryI, b, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, Multiply[-1, c], d, Multiply[-1, Add[ImaginaryI, Multiply[-1, c], Multiply[-1, d]], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, b, Add[ImaginaryI, c, d]], Int[Multiply[x, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]], Power[Add[ImaginaryI, c, Multiply[-1, d], Multiply[-1, Add[ImaginaryI, c, d], Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #62 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #64 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.2 #4, `OSR.Rubi.rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_02.ProofsRules003To004OfXByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #18, `OSR.Rubi.rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #63 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #18, `OSR.Rubi.rubi01_02_01_03Version4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule018TwoLinearsTimesQuadraticBinomialPowerReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atan[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atan[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #53 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule053ArctanOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule053ArctanOfLinearInTanhReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.62).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Atan[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #55 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule055ArctanOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule055ArctanOfLinearInCothReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #15, `OSR.Rubi.rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.62).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Atan[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Atan[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Multiply[-1, Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]]
```

### 5.3.7 #54 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule054ArccotOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule054ArccotOfLinearInTanhReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #16, `OSR.Rubi.rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.61).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Acot[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 5.3.7 #56 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule056ArccotOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule056ArccotOfLinearInCothReduction_holds_complex`.
- Review: `EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #16, `OSR.Rubi.rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.61).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Acot[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[Add[c, Multiply[-1, d]], 2], -1]}
result:     Add[Multiply[x, Acot[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]]], Star[b, Int[Multiply[x, Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```
