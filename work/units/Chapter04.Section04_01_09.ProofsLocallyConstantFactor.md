# Chapter04.Section04_01_09.ProofsLocallyConstantFactor: 4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p

File: `OSR/Rubi/Chapter04/Section04_01_09/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 4.1.9 #47 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.8).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., sin[Add[d., Multiply[e., x_]]]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Sin[Add[d, Multiply[e, x]]]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Sin[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Sin[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Sin[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.1.9 #48 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.8).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., cos[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., cos[Add[d., Multiply[e., x_]]]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Cos[Add[d, Multiply[e, x]]]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Cos[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Cos[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Cos[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.1.9 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.68).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cos[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[cos[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cos[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cos[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.68).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[sin[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[sin[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sin[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Sin[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule003PowerOfTrinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule003PowerOfTrinomialInSinRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.63).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[sin[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sin[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[u, Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule004PowerOfTrinomialInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule004PowerOfTrinomialInCosRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.63).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[cos[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cos[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[u, Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cos[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[sin[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sin[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cos[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[sin[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[cos[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cos[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Sin[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[tan[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[sin[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sin[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Tan[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cot[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[cos[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cos[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cot[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #39 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #49, `OSR.Rubi.rubi04_01_09Rule049LinearInSinOverQuadraticInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cot[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[sin[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sin[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sin[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sin[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cot[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Sin[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.1.9 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.9 #50, `OSR.Rubi.rubi04_01_09Rule050LinearInCosOverQuadraticInCosExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_09.ProofsWithPrincipalValues` (similarity 0.61).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[tan[Add[d., Multiply[e., x_]]], m_], Power[Add[a., Multiply[b., Power[cos[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cos[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cos[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cos[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Tan[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cos[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```
