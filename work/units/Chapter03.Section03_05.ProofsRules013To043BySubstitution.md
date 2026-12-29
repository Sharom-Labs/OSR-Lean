# Chapter03.Section03_05.ProofsRules013To043BySubstitution: 3.5 Miscellaneous logarithms

File: `OSR/Rubi/Chapter03/Section03_05/ProofsRules013To043BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.5 #13 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.int (.var "n"), .ne (.var "n") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.45).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[RFx_, Add[a., Multiply[b., Log[u_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], RationalFunctionQ[RFx, x]}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[Multiply[RFx, Add[a, Multiply[b, Log[u]]]], x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```

### 3.5 #13 (release), real — make the condition exact (hard)

- Rule: `integration.rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.int (.var "n"), .ne (.var "n") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.5 #10, `OSR.Rubi.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_real` in `OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction` (similarity 0.44).

```
pattern:    Int[Multiply[RFx_, Add[a., Multiply[b., Log[u_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], RationalFunctionQ[RFx, x]}
result:     With[{Set[lst, SubstForFractionalPowerOfLinear[Multiply[RFx, Add[a, Multiply[b, Log[u]]]], x]]}, Condition[Star[Multiply[Part[lst, 2], Part[lst, 4]], Subst[Int[Part[lst, 1], x], x, Power[Part[lst, 3], Multiply[1, Power[Part[lst, 2], -1]]]]], Not[FalseQ[lst]]]]
```

### 3.5 #43 (release), real — make the condition exact (hard)

- Rule: `integration.rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.ne (.var "a") (.int 0), .ne (.var "n") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.5 #10, `OSR.Rubi.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_real` in `OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction` (similarity 0.26).

```
pattern:    Int[u_, x_symbol]
Rubi tests: {NonsumQ[u]}
result:     With[{Set[lst, FunctionOfLog[Cancel[Multiply[x, u]], x]]}, Condition[Star[Multiply[1, Power[Part[lst, 3], -1]], Subst[Int[Part[lst, 1], x], x, Log[Part[lst, 2]]]], Not[FalseQ[lst]]]]
```

### 3.5 #43 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.ne (.var "a") (.int 0), .ne (.var "n") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.26).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[u_, x_symbol]
Rubi tests: {NonsumQ[u]}
result:     With[{Set[lst, FunctionOfLog[Cancel[Multiply[x, u]], x]]}, Condition[Star[Multiply[1, Power[Part[lst, 3], -1]], Subst[Int[Part[lst, 1], x], x, Log[Part[lst, 2]]]], Not[FalseQ[lst]]]]
```
