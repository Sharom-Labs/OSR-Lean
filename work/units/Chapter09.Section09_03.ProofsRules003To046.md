# Chapter09.Section09_03.ProofsRules003To046: 9.3 Miscellaneous integration rules

File: `OSR/Rubi/Chapter09/Section09_03/ProofsRules003To046.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 9.3 #46 (release), real — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[s, r]`; `Or[Or[IntegerQ[m], Or[Not[IntegerQ[r]], Not[IntegerQ[s]]]], IntegerQ[Multiply[r, Power[2, -1]]]]`; `Or[Or[IntegerQ[m], Or[Not[IntegerQ[r]], Not[IntegerQ[s]]]], IntegerQ[Multiply[r, m]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, r, s}, x], Not[IntegerQ[m]], PosQ[Add[s, Multiply[-1, r]]]}
result:     With[{Set[v, Multiply[Power[Add[Multiply[a, Power[x, r]], Multiply[b, Power[x, s]]], FracPart[m]], Power[Multiply[Power[x, Multiply[r, FracPart[m]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], FracPart[m]]], -1]]]}, Condition[Star[v, Int[Multiply[u, Power[x, Multiply[m, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], m]], x]], NeQ[Simplify[v], 1]]]
```

### 9.3 #46 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[s, r]`; `Or[Or[IntegerQ[m], Or[Not[IntegerQ[r]], Not[IntegerQ[s]]]], IntegerQ[Multiply[r, Power[2, -1]]]]`; `Or[Or[IntegerQ[m], Or[Not[IntegerQ[r]], Not[IntegerQ[s]]]], IntegerQ[Multiply[r, m]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[u., Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, r, s}, x], Not[IntegerQ[m]], PosQ[Add[s, Multiply[-1, r]]]}
result:     With[{Set[v, Multiply[Power[Add[Multiply[a, Power[x, r]], Multiply[b, Power[x, s]]], FracPart[m]], Power[Multiply[Power[x, Multiply[r, FracPart[m]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], FracPart[m]]], -1]]]}, Condition[Star[v, Int[Multiply[u, Power[x, Multiply[m, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], m]], x]], NeQ[Simplify[v], 1]]]
```

### 9.3 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #18, `OSR.Rubi.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[Multiply[a., Power[u_, n_]], v_], p.], w_], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], IntegerQ[p], Not[GtQ[n, 0]], Not[FreeQ[v, x]]}
result:     Int[Multiply[Power[u, Add[m, Multiply[n, p]]], Power[Add[a, Multiply[Power[u, Multiply[-1, n]], v]], p], w], x]
```

### 9.3 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #18, `OSR.Rubi.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[Multiply[a., Power[u_, n_]], v_], p.], w_], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], IntegerQ[p], Not[GtQ[n, 0]], Not[FreeQ[v, x]]}
result:     Int[Multiply[Power[u, Add[m, Multiply[n, p]]], Power[Add[a, Multiply[Power[u, Multiply[-1, n]], v]], p], w], x]
```
