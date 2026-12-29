# Chapter05.Section05_03_07.ProofsRules025To026ForEveryConstant: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules025To026ForEveryConstant.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.7 #25 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion_holds_complex`.
- Review: `EqQ[Power[s, 2], 1]`; `EqQ[w, Add[Power[v, 2], 1]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.47).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[u., Atan[Add[v_, Multiply[s., Sqrt[w_]]]]], x_symbol]
Rubi tests: {EqQ[Power[s, 2], 1], EqQ[w, Add[Power[v, 2], 1]]}
result:     Add[Star[Multiply[Pi, s, Power[4, -1]], Int[u, x]], Star[Multiply[1, Power[2, -1]], Int[Multiply[u, Atan[v]], x]]]
```

### 5.3.7 #26 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_complex`.
- Review: `EqQ[Power[s, 2], 1]`; `EqQ[w, Add[Power[v, 2], 1]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.46).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[u., Acot[Add[v_, Multiply[s., Sqrt[w_]]]]], x_symbol]
Rubi tests: {EqQ[Power[s, 2], 1], EqQ[w, Add[Power[v, 2], 1]]}
result:     Add[Star[Multiply[Pi, s, Power[4, -1]], Int[u, x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[u, Atan[v]], x]]]]
```
