# Chapter05.Section05_03_06.ProofsRules011To063OfQuadraticBinomialPower: 5.3.6 Exponentials of inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_06/ProofsRules011To063OfQuadraticBinomialPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

22 open tasks, easiest first.
### 5.3.6 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #15, `OSR.Rubi.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.84).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Add[n, Multiply[-1, 2, a, Add[p, 1], x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[2, Add[p, 1], Add[Multiply[2, p], 3], Power[Multiply[c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #15, `OSR.Rubi.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.82).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[-1, Add[n, Multiply[-1, 2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, d, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], Power[Multiply[d, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `EqQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.77).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], EqQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, d, n, Add[Power[n, 2], 1]], -1]]
```

### 5.3.6 #60 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #5, `OSR.Rubi.rubi01_02_02_07Rule005QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n., Acot[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]}
result:     Multiply[-1, Add[1, Multiply[a, n, x]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[p, -1]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.72).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[x_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[2, d, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[a, c, n, Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]]
```

### 5.3.6 #59 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #58, `OSR.Rubi.rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[-1, Add[n, Multiply[2, a, Add[p, 1], x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[2, Add[p, 1], Add[Multiply[2, p], 3], Power[Multiply[c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #58 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #5, `OSR.Rubi.rubi01_02_02_07Rule005QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[E, Multiply[n., Acot[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]}
result:     Multiply[-1, Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #61 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #13, `OSR.Rubi.rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.72).

```
pattern:    Int[Multiply[x_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LeQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[Add[Multiply[2, Add[p, 1]], Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[n, Add[Multiply[2, p], 3], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule020XTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[p, -1]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #2, `OSR.Rubi.rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[x_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[2, d, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[a, c, n, Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]]
```

### 5.3.6 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule022XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanClosedForm_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `EqQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], EqQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, d, n, Add[Power[n, 2], 1]], -1]]
```

### 5.3.6 #63 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LeQ[p, -1], NeQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[Add[n, Multiply[2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 3], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.3 #12, `OSR.Rubi.rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsQuotientBySquareRoot` (similarity 0.65).
  Reason: For a = 0 the result has no value.

```
pattern:    Int[Multiply[Power[E, Multiply[n., Atan[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[Add[n, Multiply[a, x]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule011ExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Atan[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[Add[n, Multiply[a, x]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n., Atan[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[d, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #60 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule060XTimesExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n., Acot[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]}
result:     Multiply[-1, Add[1, Multiply[a, n, x]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule019XTimesExpOfArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.3 #12, `OSR.Rubi.rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsQuotientBySquareRoot` (similarity 0.65).
  Reason: For a = 0 the result has no value.

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n., Atan[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n]]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[d, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule023XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[-1, Add[n, Multiply[-1, 2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, d, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], Power[Multiply[d, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #58 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_06Rule058ExpOfArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], 1], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Acot[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]}
result:     Multiply[-1, Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], 1], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 5.3.6 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule012QuadraticBinomialPowerTimesExpOfArctanReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.64).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], Not[IntegerQ[Multiply[ImaginaryI, n]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Add[n, Multiply[-1, 2, a, Add[p, 1], x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[2, Add[p, 1], Add[Multiply[2, p], 3], Power[Multiply[c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #63 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule063XSquaredTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.57).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LeQ[p, -1], NeQ[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], 0], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[Add[n, Multiply[2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 3], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[Add[Power[n, 2], Multiply[-1, 2, Add[p, 1]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule061XTimesQuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.57).

```
pattern:    Int[Multiply[x_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LeQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[Add[Multiply[2, Add[p, 1]], Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[n, Add[Multiply[2, p], 3], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```

### 5.3.6 #59 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_06Rule059QuadraticBinomialPowerTimesExpOfArccotReduction_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]], NeQ[Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]], 0], Not[And[IntegerQ[p], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]], Not[And[Not[IntegerQ[p]], IntegerQ[Multiply[Add[Multiply[ImaginaryI, n], Multiply[-1, 1]], Power[2, -1]]]]]}
result:     Add[Multiply[-1, Add[n, Multiply[2, a, Add[p, 1], x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Star[Multiply[2, Add[p, 1], Add[Multiply[2, p], 3], Power[Multiply[c, Add[Power[n, 2], Multiply[4, Power[Add[p, 1], 2]]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]]
```
