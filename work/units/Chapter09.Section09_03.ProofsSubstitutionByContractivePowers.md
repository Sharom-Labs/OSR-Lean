# Chapter09.Section09_03.ProofsSubstitutionByContractivePowers: 9.3 Miscellaneous integration rules

File: `OSR/Rubi/Chapter09/Section09_03/ProofsSubstitutionByContractivePowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 9.3 #38 (release), real — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.2.1.1 #8, `OSR.Rubi.rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.29).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], And[Not[FalseQ[lst]], SubstForFractionalPowerQ[u, Part[lst, 3], x]]]]
```

### 9.3 #38 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.2.1.1 #8, `OSR.Rubi.rubi01_02_01_01Rule008OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.29).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], And[Not[FalseQ[lst]], SubstForFractionalPowerQ[u, Part[lst, 3], x]]]]
```

### 9.3 #39 (release), real — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.28).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfQuotientOfLinears[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```

### 9.3 #39 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.28).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfQuotientOfLinears[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```

### 9.3 #67 (release), real — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.28).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```

### 9.3 #67 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder`. Current proof: `OSR.Rubi.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter09.Section09_03.ProofsSubstitutionByContractivePowers.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For real n > 1, the reciprocal exponent contracts the principal argument and reconstructs the original affine map or quotient without a branch change.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.28).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[u, x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```
