# Chapter03.Section03_01_01.ProofsRules005To006OfPowerOfLinearInLogOfXPowerBySubstitution: 3.1.1 (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_01/ProofsRules005To006OfPowerOfLinearInLogOfXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.1.1 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.7.9 #102, `OSR.Rubi.rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_09.ProofsRules023To104` (similarity 0.79).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x]}
result:     Star[Multiply[x, Power[Multiply[n, Power[Multiply[c, Power[x, n]], Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[x, Power[n, -1]]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.1 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_real`.
- Review: `IntegerQ[Power[n, -1]]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (similarity 0.71).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], IntegerQ[Multiply[1, Power[n, -1]]]}
result:     Star[Multiply[1, Power[Multiply[n, Power[c, Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[x, Power[n, -1]]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.1 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x]}
result:     Star[Multiply[x, Power[Multiply[n, Power[Multiply[c, Power[x, n]], Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[x, Power[n, -1]]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.1 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Power[n, -1]]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.7).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], IntegerQ[Multiply[1, Power[n, -1]]]}
result:     Star[Multiply[1, Power[Multiply[n, Power[c, Multiply[1, Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[x, Power[n, -1]]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```
