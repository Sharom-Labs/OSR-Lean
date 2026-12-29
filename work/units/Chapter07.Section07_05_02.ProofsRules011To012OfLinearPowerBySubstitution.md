# Chapter07.Section07_05_02.ProofsRules011To012OfLinearPowerBySubstitution: 7.5.2 Miscellaneous inverse hyperbolic secant

File: `OSR/Rubi/Chapter07/Section07_05_02/ProofsRules011To012OfLinearPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.5.2 #11 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_complex`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #19, `OSR.Rubi.rubi07_05_02Rule019ExpOfArcsechReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Asech[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x], Tanh[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Sech[x]]], m]], x], x, Asech[Add[c, Multiply[d, x]]]]]
```

### 7.5.2 #11 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution_holds_real`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #1, `OSR.Rubi.rubi07_05_02Rule001ArcsechOfLinearReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.52).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Asech[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x], Tanh[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Sech[x]]], m]], x], x, Asech[Add[c, Multiply[d, x]]]]]
```

### 7.5.2 #12 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_complex`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #19, `OSR.Rubi.rubi07_05_02Rule019ExpOfArcsechReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.48).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Acsch[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x], Coth[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Csch[x]]], m]], x], x, Acsch[Add[c, Multiply[d, x]]]]]
```

### 7.5.2 #12 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution_holds_real`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.46).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Acsch[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x], Coth[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Csch[x]]], m]], x], x, Acsch[Add[c, Multiply[d, x]]]]]
```
