# Chapter01.Section01_01_04_01.ProofsReductions: 1.1.4.1 (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_01/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.4.1 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_real`.
- Review: `NeQ[n, j]`; `EqQ[Add[Multiply[j, p], Multiply[-1, n], j, 1], 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.61).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, j, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], EqQ[Add[Multiply[j, p], Multiply[-1, n], j, 1], 0]}
result:     Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, Add[n, Multiply[-1, j]], Add[p, 1], Power[x, Add[n, Multiply[-1, 1]]]], -1]]
```

### 1.1.4.1 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_complex`.
- Review: `NeQ[n, j]`; `EqQ[Add[Multiply[j, p], Multiply[-1, n], j, 1], 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.61).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, j, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], EqQ[Add[Multiply[j, p], Multiply[-1, n], j, 1], 0]}
result:     Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, Add[n, Multiply[-1, j]], Add[p, 1], Power[x, Add[n, Multiply[-1, 1]]]], -1]]
```

### 1.1.4.1 #10 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_04_01Rule010PowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_real`.
- Review: `NeQ[n, j]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.48).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, j, n}, x], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], NeQ[n, j], EqQ[Simplify[Add[Multiply[j, p], 1]], 0]}
result:     Add[Multiply[-1, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1], Power[x, Add[j, Multiply[-1, 1]]]], -1]], Star[Multiply[Add[Multiply[n, p], n, Multiply[-1, j], 1], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1]], -1]], Int[Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Power[x, j], -1]], x]]]
```

### 1.1.4.1 #10 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_04_01Rule010PowerOfXPowerSumReduction`. Current proof: `OSR.Rubi.rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_complex`.
- Review: `NeQ[n, j]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.48).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, j, n}, x], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], NeQ[n, j], EqQ[Simplify[Add[Multiply[j, p], 1]], 0]}
result:     Add[Multiply[-1, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1], Power[x, Add[j, Multiply[-1, 1]]]], -1]], Star[Multiply[Add[Multiply[n, p], n, Multiply[-1, j], 1], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1]], -1]], Int[Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Power[x, j], -1]], x]]]
```
