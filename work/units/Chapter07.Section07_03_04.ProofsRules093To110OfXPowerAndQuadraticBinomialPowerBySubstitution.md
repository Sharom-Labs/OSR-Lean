# Chapter07.Section07_03_04.ProofsRules093To110OfXPowerAndQuadraticBinomialPowerBySubstitution: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules093To110OfXPowerAndQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.4 #110 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[Add[q, Power[2, -1]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[Multiply[Power[c, 2], Power[x, 2]], Multiply[-1, 1]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Multiply[Power[c, m], Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cosh[x], m], Power[Power[Sinh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #110 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[Add[q, Power[2, -1]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[Multiply[Power[c, 2], Power[x, 2]], Multiply[-1, 1]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Multiply[Power[c, m], Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cosh[x], m], Power[Power[Sinh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #109 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #6, `OSR.Rubi.rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.65).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m < -1.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cosh[x], m], Power[Power[Sinh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #109 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #6, `OSR.Rubi.rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.65).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m < -1.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Cosh[x], m], Power[Power[Sinh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #107 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[Add[m, Multiply[2, q], 1]]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.57).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Sinh[x], m], Power[Power[Cosh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #107 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[m]`; `IntegerQ[Add[m, Multiply[2, q], 1]]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.57).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[m, 0], ILtQ[Add[m, Multiply[2, q], 1], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Sinh[x], m], Power[Power[Cosh[x], Add[m, Multiply[2, Add[q, 1]]]], -1]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #93 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule093PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule093PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.48).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Sqrt[d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #93 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule093PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule093PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.48).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Sqrt[d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x]], x], x, Atanh[Multiply[c, x]]]]
```
