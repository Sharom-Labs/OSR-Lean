# Chapter03.Section03_02_02.ProofsRules004To011OfTwoLinearPowersAndPowerOfLinearInLogOfTwoLinearPowersBySubstitution: 3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_02/ProofsRules004To011OfTwoLinearPowersAndPowerOfLinearInLogOfTwoLinearPowersBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 3.2.2 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[Multiply[b, h], Multiply[-1, a, i], Multiply[-1, Add[Multiply[d, h], Multiply[-1, c, i]], x]], q], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[Multiply[b, h], Multiply[-1, a, i], Multiply[-1, Add[Multiply[d, h], Multiply[-1, c, i]], x]], q], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[Multiply[b, h], Multiply[-1, a, i], Multiply[-1, Add[Multiply[d, h], Multiply[-1, c, i]], x]], q], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[Multiply[b, h], Multiply[-1, a, i], Multiply[-1, Add[Multiply[d, h], Multiply[-1, c, i]], x]], q], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[q, 1]], Power[Multiply[i, Power[d, -1]], q]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, q], IGtQ[p, 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[q, 1]], Power[Multiply[i, Power[d, -1]], q]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n, p}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0], IntegersQ[m, q]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, q, 1]], Power[Multiply[g, Power[b, -1]], m], Power[Multiply[i, Power[d, -1]], q]], Subst[Int[Multiply[Power[x, m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.2 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0]`; `IntegerQ[m]`; `IntegerQ[q]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[h., Multiply[i., x_]], q.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, A, B, n, p}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], EqQ[Add[Multiply[d, h], Multiply[-1, c, i]], 0], IntegersQ[m, q]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, q, 1]], Power[Multiply[g, Power[b, -1]], m], Power[Multiply[i, Power[d, -1]], q]], Subst[Int[Multiply[Power[x, m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, q, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```
