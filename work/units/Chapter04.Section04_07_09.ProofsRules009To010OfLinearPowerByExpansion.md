# Chapter04.Section04_07_09.ProofsRules009To010OfLinearPowerByExpansion: 4.7.9 Active trig functions

File: `OSR/Rubi/Chapter04/Section04_07_09/ProofsRules009To010OfLinearPowerByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.7.9 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansion`. Current proof: `OSR.Rubi.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansion_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if d = 0 and cos c = 0. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansionNondegenerate states that with RUBI's own condition n > 1.
- Closest exact range: 4.7.9 #21, `OSR.Rubi.rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Sin[Add[c., Multiply[d., x_]]], n_], Power[Add[a_, Multiply[b., Cos[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], IGtQ[n, 1], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Sin[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]]], x]], Multiply[-1, Star[Multiply[1, Power[b, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Sin[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]], Cos[Add[c, Multiply[d, x]]]], x]]]]
```

### 4.7.9 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansion`. Current proof: `OSR.Rubi.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansion_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if d = 0 and cos c = 0. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi04_07_09Rule010LinearPowerTimesSinPowerOverLinearInCosExpansionNondegenerate states that with RUBI's own condition n > 1.
- Closest exact range: 4.7.9 #21, `OSR.Rubi.rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Sin[Add[c., Multiply[d., x_]]], n_], Power[Add[a_, Multiply[b., Cos[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], IGtQ[n, 1], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Sin[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]]], x]], Multiply[-1, Star[Multiply[1, Power[b, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Sin[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]], Cos[Add[c, Multiply[d, x]]]], x]]]]
```

### 4.7.9 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansion_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if d = 0 and sin c = 0. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansionNondegenerate states that with RUBI's own condition n > 1.
- Closest exact range: 4.7.9 #21, `OSR.Rubi.rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Cos[Add[c., Multiply[d., x_]]], n_], Power[Add[a_, Multiply[b., Sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], IGtQ[n, 1], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Cos[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]]], x]], Multiply[-1, Star[Multiply[1, Power[b, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Cos[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]], Sin[Add[c, Multiply[d, x]]]], x]]]]
```

### 4.7.9 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansion_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if d = 0 and sin c = 0. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi04_07_09Rule009LinearPowerTimesCosPowerOverLinearInSinExpansionNondegenerate states that with RUBI's own condition n > 1.
- Closest exact range: 4.7.9 #21, `OSR.Rubi.rubi04_07_09Rule021LinearPowerTimesCscPowerOverLinearInSinExpansionListCopy_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules021To022OfLinearPowerByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Cos[Add[c., Multiply[d., x_]]], n_], Power[Add[a_, Multiply[b., Sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], IGtQ[n, 1], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Cos[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]]], x]], Multiply[-1, Star[Multiply[1, Power[b, -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], m], Power[Cos[Add[c, Multiply[d, x]]], Add[n, Multiply[-1, 2]]], Sin[Add[c, Multiply[d, x]]]], x]]]]
```
