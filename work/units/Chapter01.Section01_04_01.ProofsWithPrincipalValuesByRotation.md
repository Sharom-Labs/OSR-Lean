# Chapter01.Section01_04_01.ProofsWithPrincipalValuesByRotation: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.4.1 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `Not[IntegerQ[n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #22, `OSR.Rubi.rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion` (similarity 0.72).

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., v_]], m_], Power[Add[c_, Multiply[d., v_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], Not[Or[Or[IntegerQ[m], IntegerQ[n]], GtQ[Multiply[b, Power[d, -1]], 0]]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, v]], m], Power[Power[Add[c, Multiply[d, v]], m], -1]], Int[Multiply[u, Power[Add[c, Multiply[d, v]], Add[m, n]]], x]]
```

### 1.4.1 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0), .nint (.var "m"), .nint (.var "n"), .ne (.var "u") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "v") (.int 0), .ne (.var "m") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The condition b/d > 0 is needed in general: (a + b v)^m is ((b/d) (c + d v))^m, and the result needs (b/d)^m (c + d v)^m in its place. Over ℂ, for another b/d, the two differ by the factor exp(±2 π i m) where the arguments of b/d and c + d v add up to more than π or less than -π, and c + d v takes every value.
- Closest exact range: 1.2.3.3 #22, `OSR.Rubi.rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion` (similarity 0.67).

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., v_]], m_], Power[Add[c_, Multiply[d., v_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], GtQ[Multiply[b, Power[d, -1]], 0], Not[Or[IntegerQ[m], IntegerQ[n]]]}
result:     Star[Power[Multiply[b, Power[d, -1]], m], Int[Multiply[u, Power[Add[c, Multiply[d, v]], Add[m, n]]], x]]
```

### 1.4.1 #14 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `Not[IntegerQ[n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.49).

```
pattern:    Int[Multiply[u., Power[Add[a_, Multiply[b., v_]], m_], Power[Add[c_, Multiply[d., v_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], Not[Or[Or[IntegerQ[m], IntegerQ[n]], GtQ[Multiply[b, Power[d, -1]], 0]]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, v]], m], Power[Power[Add[c, Multiply[d, v]], m], -1]], Int[Multiply[u, Power[Add[c, Multiply[d, v]], Add[m, n]]], x]]
```
