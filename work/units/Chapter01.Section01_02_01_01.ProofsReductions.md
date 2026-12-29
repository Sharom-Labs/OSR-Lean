# Chapter01.Section01_02_01_01.ProofsReductions: 1.2.1.1 (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_01/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.1 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_01Rule002QuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1]}
result:     Multiply[2, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[Multiply[2, p], 1], Add[b, Multiply[2, c, x]]], -1]]
```

### 1.2.1.1 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_01Rule002QuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule002QuadraticPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1]}
result:     Multiply[2, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[Multiply[2, p], 1], Add[b, Multiply[2, c, x]]], -1]]
```

### 1.2.1.1 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_01Rule004QuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{b, c}, x], IntegerQ[p]}
result:     Int[ExpandIntegrand[Multiply[Power[x, p], Power[Add[b, Multiply[c, x]], p]], x], x]
```

### 1.2.1.1 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_01Rule004QuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule004QuadraticPowerRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{b, c}, x], IntegerQ[p]}
result:     Int[ExpandIntegrand[Multiply[Power[x, p], Power[Add[b, Multiply[c, x]], p]], x], x]
```
