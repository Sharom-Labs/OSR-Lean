# Chapter05.Section05_03_04.ProofsRules093To110OfXPowerAndQuadraticBinomialPowerBySubstitution: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules093To110OfXPowerAndQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 5.3.4 #110 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[Add[q, Power[2, -1]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[d, Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Multiply[Power[c, m], Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cos[x], m], Power[Power[Sin[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #110 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[Add[q, Power[2, -1]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[d, Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Multiply[Power[c, m], Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cos[x], m], Power[Power[Sin[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #109 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #6, `OSR.Rubi.rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cos[x], m], Power[Power[Sin[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #109 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #6, `OSR.Rubi.rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cos[x], m], Power[Power[Sin[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acot[Multiply[c, x]]]]
```

### 5.3.4 #107 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[Add[m, Multiply[2, q], 1]]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Sin[x], m], Power[Power[Cos[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Atan[Multiply[c, x]]]]
```

### 5.3.4 #107 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `IntegerQ[m]`; `IntegerQ[Add[m, Multiply[2, q], 1]]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Sin[x], m], Power[Power[Cos[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Atan[Multiply[c, x]]]]
```

### 5.3.4 #93 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Sqrt[d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csc[x]], x], x, Atan[Multiply[c, x]]]]
```

### 5.3.4 #93 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_03_04Rule093PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Sqrt[d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csc[x]], x], x, Atan[Multiply[c, x]]]]
```
