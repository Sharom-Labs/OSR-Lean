# Chapter01.Section01_01_02_01.ProofsWithPrincipalValuesByRotation: 1.1.2.1 (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_01/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.2.1 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_complex`.
- Review: `NeQ[Rt[Multiply[b, Power[a, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], GtQ[a, 0], PosQ[Multiply[b, Power[a, -1]]]}
result:     Multiply[2, Power[Multiply[Power[a, Multiply[3, Power[4, -1]]], Rt[Multiply[b, Power[a, -1]], 2]], -1], EllipticF[Multiply[1, Power[2, -1], Atan[Multiply[Rt[Multiply[b, Power[a, -1]], 2], x]]], 2]]
```

### 1.1.2.1 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_complex`.
- Review: `NeQ[Rt[Multiply[b, Power[a, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[5, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], GtQ[a, 0], PosQ[Multiply[b, Power[a, -1]]]}
result:     Multiply[2, Power[Multiply[Power[a, Multiply[5, Power[4, -1]]], Rt[Multiply[b, Power[a, -1]], 2]], -1], EllipticE[Multiply[1, Power[2, -1], Atan[Multiply[Rt[Multiply[b, Power[a, -1]], 2], x]]], 2]]
```

### 1.1.2.1 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_complex`.
- Review: `NeQ[Rt[Multiply[-1, b, Power[a, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.68).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], GtQ[a, 0], NegQ[Multiply[b, Power[a, -1]]]}
result:     Multiply[2, Power[Multiply[Power[a, Multiply[1, Power[4, -1]]], Rt[Multiply[-1, b, Power[a, -1]], 2]], -1], EllipticE[Multiply[1, Power[2, -1], Asin[Multiply[Rt[Multiply[-1, b, Power[a, -1]], 2], x]]], 2]]
```

### 1.1.2.1 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_complex`.
- Review: `NeQ[Rt[Multiply[-1, b, Power[a, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.68).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], GtQ[a, 0], NegQ[Multiply[b, Power[a, -1]]]}
result:     Multiply[2, Power[Multiply[Power[a, Multiply[3, Power[4, -1]]], Rt[Multiply[-1, b, Power[a, -1]], 2]], -1], EllipticF[Multiply[1, Power[2, -1], Asin[Multiply[Rt[Multiply[-1, b, Power[a, -1]], 2], x]]], 2]]
```
