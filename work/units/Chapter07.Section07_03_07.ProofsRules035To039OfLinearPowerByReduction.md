# Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction: 7.3.7 Miscellaneous inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_07/ProofsRules035To039OfLinearPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.7 #35 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #35 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule035LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #39, `OSR.Rubi.rubi07_03_07Rule039LinearPowerTimesArctanhOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules035To039OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #36 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #40, `OSR.Rubi.rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #36 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule036LinearPowerTimesArccothOfLinearInTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #40, `OSR.Rubi.rubi07_03_07Rule040LinearPowerTimesArccothOfLinearInTanhReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Tanh[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Tanh[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #37 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #41, `OSR.Rubi.rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #37 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule037LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #41, `OSR.Rubi.rubi07_03_07Rule041LinearPowerTimesArctanhOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules040To041OfLinearPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Atanh[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Atanh[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #38 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #42, `OSR.Rubi.rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```

### 7.3.7 #38 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule038LinearPowerTimesArccothOfLinearInCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #42, `OSR.Rubi.rubi07_03_07Rule042LinearPowerTimesArccothOfLinearInCothReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acoth[Add[c., Multiply[d., Coth[Add[a., Multiply[b., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[m, 0], EqQ[Power[Add[c, Multiply[-1, d]], 2], 1]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acoth[Add[c, Multiply[d, Coth[Add[a, Multiply[b, x]]]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Power[Add[c, Multiply[-1, d], Multiply[-1, c, Power[E, Add[Multiply[2, a], Multiply[2, b, x]]]]], -1]], x]]]
```
