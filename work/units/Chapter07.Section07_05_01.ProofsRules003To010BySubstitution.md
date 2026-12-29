# Chapter07.Section07_05_01.ProofsRules003To010BySubstitution: 7.5.1 u (a+b arcsech(c x))^n

File: `OSR/Rubi/Chapter07/Section07_05_01/ProofsRules003To010BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.5.1 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #4, `OSR.Rubi.rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules003To010BySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[n], IntegerQ[m], Or[GtQ[n, 0], LtQ[m, -1]]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Csch[x], Add[m, 1]], Coth[x]], x], x, Acsch[Multiply[c, x]]]]
```

### 7.5.1 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #4, `OSR.Rubi.rubi07_05_01Rule004PowerOfLinearInArccschSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules003To010BySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[n], IntegerQ[m], Or[GtQ[n, 0], LtQ[m, -1]]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Csch[x], Add[m, 1]], Coth[x]], x], x, Acsch[Multiply[c, x]]]]
```

### 7.5.1 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #3, `OSR.Rubi.rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules003To010BySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[n], IntegerQ[m], Or[GtQ[n, 0], LtQ[m, -1]]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sech[x], Add[m, 1]], Tanh[x]], x], x, Asech[Multiply[c, x]]]]
```

### 7.5.1 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #3, `OSR.Rubi.rubi07_05_01Rule003PowerOfLinearInArcsechSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules003To010BySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[n], IntegerQ[m], Or[GtQ[n, 0], LtQ[m, -1]]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sech[x], Add[m, 1]], Tanh[x]], x], x, Asech[Multiply[c, x]]]]
```
