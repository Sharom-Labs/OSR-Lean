# Chapter01.Section01_02_01_02.ProofsClosedForms: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsClosedForms.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

14 open tasks, easiest first.
### 1.2.1.2 #9 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule009LinearOverQuadraticToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule009LinearOverQuadraticToThreeHalvesClosedForm_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[-2, Add[Multiply[b, d], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]]
```

### 1.2.1.2 #9 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule009LinearOverQuadraticToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule009LinearOverQuadraticToThreeHalvesClosedForm_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[-2, Add[Multiply[b, d], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]]
```

### 1.2.1.2 #21 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule021LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule021LinearPowerTimesQuadraticPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]]
```

### 1.2.1.2 #21 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule021LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule021LinearPowerTimesQuadraticPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]]
```

### 1.2.1.2 #23 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule023LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule023LinearPowerTimesQuadraticPowerClosedForm_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[e, 0]`; `NeQ[m, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], 2], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]]
```

### 1.2.1.2 #23 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule023LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule023LinearPowerTimesQuadraticPowerClosedForm_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[e, 0]`; `NeQ[m, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], 2], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]]
```

### 1.2.1.2 #55 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule055LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule055LinearPowerTimesQuadraticPowerClosedForm_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[p, -1]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[p, -1]}
result:     Multiply[2, c, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]
```

### 1.2.1.2 #55 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule055LinearPowerTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule055LinearPowerTimesQuadraticPowerClosedForm_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[p, -1]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[p, -1]}
result:     Multiply[2, c, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]
```

### 1.2.1.2 #24 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule024LinearPowerTimesQuadraticBinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule024LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[e, 0]`; `NeQ[m, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], 2], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, c, d, Add[p, 1]], -1]]
```

### 1.2.1.2 #24 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule024LinearPowerTimesQuadraticBinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule024LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[e, 0]`; `NeQ[m, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], 2], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, c, d, Add[p, 1]], -1]]
```

### 1.2.1.2 #22 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule022LinearPowerTimesQuadraticBinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule022LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.61).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]]
```

### 1.2.1.2 #22 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule022LinearPowerTimesQuadraticBinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule022LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #61, `OSR.Rubi.rubi01_02_01_02Version4_16Rule061OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.61).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0]}
result:     Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]]
```

### 1.2.1.2 #10 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule010LinearOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule010LinearOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.59).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Power[Add[a_, Multiply[c., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x]}
result:     Multiply[Add[Multiply[-1, a, e], Multiply[c, d, x]], Power[Multiply[a, c, Sqrt[Add[a, Multiply[c, Power[x, 2]]]]], -1]]
```

### 1.2.1.2 #10 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule010LinearOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule010LinearOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.59).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Power[Add[a_, Multiply[c., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x]}
result:     Multiply[Add[Multiply[-1, a, e], Multiply[c, d, x]], Power[Multiply[a, c, Sqrt[Add[a, Multiply[c, Power[x, 2]]]]], -1]]
```
