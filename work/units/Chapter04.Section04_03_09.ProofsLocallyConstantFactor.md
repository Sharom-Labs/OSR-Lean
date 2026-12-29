# Chapter04.Section04_03_09.ProofsLocallyConstantFactor: 4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p

File: `OSR/Rubi/Chapter04/Section04_03_09/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 4.3.9 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule029LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #31, `OSR.Rubi.rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.78).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., tan[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., tan[Add[d., Multiply[e., x_]]]], Multiply[c., Power[tan[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Tan[Add[d, Multiply[e, x]]]], Multiply[c, Power[Tan[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Tan[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Tan[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Tan[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.3.9 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule030LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #32, `OSR.Rubi.rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.78).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., cot[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., cot[Add[d., Multiply[e., x_]]]], Multiply[c., Power[cot[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Cot[Add[d, Multiply[e, x]]]], Multiply[c, Power[Cot[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Cot[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Cot[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Cot[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.3.9 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #31, `OSR.Rubi.rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.66).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[tan[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[tan[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[tan[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Tan[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Tan[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Tan[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.3.9 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule018CotPowerTimesPowerOfTrinomialInCotRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #32, `OSR.Rubi.rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.66).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cot[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[cot[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cot[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cot[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cot[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cot[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.3.9 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule023CotPowerTimesPowerOfTrinomialInTanRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #31, `OSR.Rubi.rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.64).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[cot[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[tan[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[tan[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Tan[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Tan[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Cot[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.3.9 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule024TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #32, `OSR.Rubi.rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.64).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[tan[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[cot[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cot[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cot[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cot[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Tan[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.3.9 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule003PowerOfTrinomialInTanRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule003PowerOfTrinomialInTanRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #31, `OSR.Rubi.rubi04_03_09Rule031LinearInTanOverQuadraticInTanExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.6).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[tan[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[tan[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Tan[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Tan[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Power[Add[b, Multiply[2, c, Power[Tan[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], x]]
```

### 4.3.9 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_09Rule004PowerOfTrinomialInCotRewriting`. Current proof: `OSR.Rubi.rubi04_03_09Rule004PowerOfTrinomialInCotRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.9 #32, `OSR.Rubi.rubi04_03_09Rule032LinearInCotOverQuadraticInCotExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_09.ProofsWithPrincipalValues` (similarity 0.6).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[cot[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[cot[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Cot[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Cot[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Power[Add[b, Multiply[2, c, Power[Cot[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], x]]
```
