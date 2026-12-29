# Chapter05.Section05_03_04.ProofsRules025To094OfPowerOfLinearInArccotBySubstitution: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules025To094OfPowerOfLinearInArccotBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 5.3.4 #44 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[Add[q, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #141, `OSR.Rubi.rubi05_03_04Rule141ArccotOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], ILtQ[Multiply[2, Add[q, 1]], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[d, Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sin[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #94 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule094PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.64).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, c, x, Sqrt[Add[1, Multiply[1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sec[x]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule026PowerOfLinearInArccotOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, x, Sqrt[Add[1, Multiply[1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csc[x]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #43 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #6, `OSR.Rubi.rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], ILtQ[Multiply[2, Add[q, 1]], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[d, q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sin[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #41 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], ILtQ[Multiply[2, Add[q, 1]], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Cos[x], Multiply[2, Add[q, 1]]], -1]], x], x, Atan[Multiply[c, x]]]]
```

### 5.3.4 #25 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Multiply[c, Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sec[x]], x], x, Atan[Multiply[c, x]]]]
```
