# Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules001To025OfQuadraticPower: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsReductionsEquationVersion4_16Rules001To025OfQuadraticPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.1.2 #25 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule025LinearSquaredTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule025LinearSquaredTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], 2], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], LtQ[p, -1]}
result:     Add[Multiply[e, Add[d, Multiply[e, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]], Multiply[-1, Power[e, 2], Add[p, 2], Power[Multiply[c, Add[p, 1]], -1], Int[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], x]]]
```

### 1.2.1.2 #25 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule025LinearSquaredTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule025LinearSquaredTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], 2], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], LtQ[p, -1]}
result:     Add[Multiply[e, Add[d, Multiply[e, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]], Multiply[-1, Power[e, 2], Add[p, 2], Power[Multiply[c, Add[p, 1]], -1], Int[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], x]]]
```

### 1.2.1.2 #5 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting_holds_real`.
- Review: `IntegerQ[p]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], IGtQ[p, 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, 1]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.2 #5 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting_holds_complex`.
- Review: `IntegerQ[p]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], IGtQ[p, 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[p, 1]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.2 #1 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[p]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[p]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.2 #1 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[p]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[p]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```
