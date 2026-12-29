# Chapter05.Section05_05_02.ProofsRules009To018BySubstitution: 5.5.2 Miscellaneous inverse secant

File: `OSR/Rubi/Chapter05/Section05_05_02/ProofsRules009To018BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.5.2 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_real`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.2 #18, `OSR.Rubi.rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_05_02.ProofsRules009To018BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Acsc[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csc[x], Cot[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Csc[x]]], m]], x], x, Acsc[Add[c, Multiply[d, x]]]]]
```

### 5.5.2 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution_holds_complex`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.2 #18, `OSR.Rubi.rubi05_05_02Rule018FunctionTimesExpOfPowerOfArccscOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_02.ProofsRules009To018BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Acsc[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csc[x], Cot[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Csc[x]]], m]], x], x, Acsc[Add[c, Multiply[d, x]]]]]
```

### 5.5.2 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_real`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.2 #17, `OSR.Rubi.rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_05_02.ProofsRules009To018BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Asec[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sec[x], Tan[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Sec[x]]], m]], x], x, Asec[Add[c, Multiply[d, x]]]]]
```

### 5.5.2 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution_holds_complex`.
- Review: `NeQ[d, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.2 #17, `OSR.Rubi.rubi05_05_02Rule017FunctionTimesExpOfPowerOfArcsecOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_02.ProofsRules009To018BySubstitution` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Power[Add[a., Multiply[b., Asec[Add[c_, Multiply[d., x_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], IGtQ[p, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[d, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sec[x], Tan[x], Power[Add[Multiply[d, e], Multiply[-1, c, f], Multiply[f, Sec[x]]], m]], x], x, Asec[Add[c, Multiply[d, x]]]]]
```
