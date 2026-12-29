# Chapter01.Section01_04_01.ProofsRules031To033OfPowerOfXPowerSumByRewriting: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsRules031To033OfPowerOfXPowerSumByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.4.1 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, r, s, t}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]]], p], Fx], x]
```

### 1.4.1 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]], Multiply[d., Power[x_, q.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, r, s, t, q}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], PosQ[Add[q, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]], Multiply[d, Power[x, Add[q, Multiply[-1, r]]]]], p], Fx], x]
```

### 1.4.1 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, r, s}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p], Fx], x]
```

### 1.4.1 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.58).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, r, s}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p], Fx], x]
```

### 1.4.1 #32 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.49).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, r, s, t}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]]], p], Fx], x]
```

### 1.4.1 #33 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting`. Current proof: `OSR.Rubi.rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.43).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]], Multiply[d., Power[x_, q.]]], p.], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, r, s, t, q}, x], IntegerQ[p], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], PosQ[Add[q, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[u, 1]]]}
result:     Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]], Multiply[d, Power[x, Add[q, Multiply[-1, r]]]]], p], Fx], x]
```
