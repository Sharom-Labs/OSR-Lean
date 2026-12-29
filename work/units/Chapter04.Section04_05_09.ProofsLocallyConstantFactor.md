# Chapter04.Section04_05_09.ProofsLocallyConstantFactor: 4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p

File: `OSR/Rubi/Chapter04/Section04_05_09/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 4.5.9 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #25, `OSR.Rubi.rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.8).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sec[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., sec[Add[d., Multiply[e., x_]]]], Multiply[c., Power[sec[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Sec[Add[d, Multiply[e, x]]]], Multiply[c, Power[Sec[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Sec[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Sec[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Sec[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.5.9 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #26, `OSR.Rubi.rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.8).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., csc[Add[d., Multiply[e., x_]]]]], Power[Add[a_, Multiply[b., csc[Add[d., Multiply[e., x_]]]], Multiply[c., Power[csc[Add[d., Multiply[e., x_]]], 2]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Csc[Add[d, Multiply[e, x]]]], Multiply[c, Power[Csc[Add[d, Multiply[e, x]]], 2]]], n], Power[Power[Add[b, Multiply[2, c, Csc[Add[d, Multiply[e, x]]]]], Multiply[2, n]], -1]], Int[Multiply[Add[A, Multiply[B, Csc[Add[d, Multiply[e, x]]]]], Power[Add[b, Multiply[2, c, Csc[Add[d, Multiply[e, x]]]]], Multiply[2, n]]], x]]
```

### 4.5.9 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #25, `OSR.Rubi.rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.68).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[sec[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[sec[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sec[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sec[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sec[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sec[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Sec[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Sec[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.5.9 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #26, `OSR.Rubi.rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.68).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Multiply[Power[csc[Add[d., Multiply[e., x_]]], m.], Power[Add[a., Multiply[b., Power[csc[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[csc[Add[d., Multiply[e., x_]]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Csc[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Csc[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Csc[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[Power[Csc[Add[d, Multiply[e, x]]], m], Power[Add[b, Multiply[2, c, Power[Csc[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.5.9 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule003PowerOfTrinomialInSecRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule003PowerOfTrinomialInSecRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #25, `OSR.Rubi.rubi04_05_09Rule025LinearInSecOverQuadraticInSecExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.63).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[sec[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[sec[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Sec[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Sec[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Sec[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[u, Power[Add[b, Multiply[2, c, Power[Sec[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```

### 4.5.9 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_09Rule004PowerOfTrinomialInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_09Rule004PowerOfTrinomialInCscRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.9 #26, `OSR.Rubi.rubi04_05_09Rule026LinearInCscOverQuadraticInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_09.ProofsWithPrincipalValues` (similarity 0.63).
  Reason: For the other parameters the result has no value: it divides by √(b^2 - 4 a c), and for c = 0 one of the denominators b ± √(b^2) of the new integrals is 0.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[csc[Add[d., Multiply[e., x_]]], n.]], Multiply[c., Power[csc[Add[d., Multiply[e., x_]]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[Csc[Add[d, Multiply[e, x]]], n]], Multiply[c, Power[Csc[Add[d, Multiply[e, x]]], Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[Csc[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]], -1]], Int[Multiply[u, Power[Add[b, Multiply[2, c, Power[Csc[Add[d, Multiply[e, x]]], n]]], Multiply[2, p]]], x]]
```
