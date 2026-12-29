# Chapter03.Section03_01_02.ProofsRules002To010OfPowerOfLinearInLogOfXPowerBySubstitution: 3.1.2 (d x)^m (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_02/ProofsRules002To010OfPowerOfLinearInLogOfXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.1.2 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.86).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x]}
result:     Star[Multiply[Power[Multiply[d, x], Add[m, 1]], Power[Multiply[d, n, Power[Multiply[c, Power[x, n]], Multiply[Add[m, 1], Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[Add[m, 1], Power[n, -1], x]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.2 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution`. Current proof: `OSR.Rubi.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #84, `OSR.Rubi.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.86).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x]}
result:     Star[Multiply[Power[Multiply[d, x], Add[m, 1]], Power[Multiply[d, n, Power[Multiply[c, Power[x, n]], Multiply[Add[m, 1], Power[n, -1]]]], -1]], Subst[Int[Multiply[Power[E, Multiply[Add[m, 1], Power[n, -1], x]], Power[Add[a, Multiply[b, x]], p]], x], x, Log[Multiply[c, Power[x, n]]]]]
```

### 3.1.2 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.81).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x]}
result:     Star[Multiply[1, Power[Multiply[b, n], -1]], Subst[Int[Power[x, p], x], x, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]]
```

### 3.1.2 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.81).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], p.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x]}
result:     Star[Multiply[1, Power[Multiply[b, n], -1]], Subst[Int[Power[x, p], x], x, Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]]]
```
