# Chapter01.Section01_01_02_01.ProofsLocallyConstantFactor: 1.1.2.1 (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.2.1 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_complex`.
- Review: `Defined[Log[a]]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.8).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[5, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PosQ[a], PosQ[Multiply[b, Power[a, -1]]]}
result:     Star[Multiply[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]], Power[Multiply[a, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]], Int[Multiply[1, Power[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[5, Power[4, -1]]], -1]], x]]
```

### 1.1.2.1 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_complex`.
- Review: `Defined[Log[a]]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.79).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PosQ[a]}
result:     Star[Multiply[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]], Power[Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]], -1]], Int[Multiply[1, Power[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]], -1]], x]]
```

### 1.1.2.1 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_complex`.
- Review: `Defined[Log[a]]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.79).

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PosQ[a]}
result:     Star[Multiply[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[3, Power[4, -1]]], Power[Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[3, Power[4, -1]]], -1]], Int[Multiply[1, Power[Power[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]], Multiply[3, Power[4, -1]]], -1]], x]]
```

### 1.1.2.1 #1 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_02_01Rule001XPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule001XPowerRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "p")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #18, `OSR.Rubi.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions` (similarity 0.52).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Multiply[b., Power[x_, 2]], p_], x_symbol]
Rubi tests: {FreeQ[{b, p}, x]}
result:     Star[Multiply[Power[b, IntPart[p]], Power[Multiply[b, Power[x, 2]], FracPart[p]], Power[Power[x, Multiply[2, FracPart[p]]], -1]], Int[Power[x, Multiply[2, p]], x]]
```
