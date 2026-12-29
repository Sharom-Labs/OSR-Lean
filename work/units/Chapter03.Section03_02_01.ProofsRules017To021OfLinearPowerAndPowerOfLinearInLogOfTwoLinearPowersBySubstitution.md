# Chapter03.Section03_02_01.ProofsRules017To021OfLinearPowerAndPowerOfLinearInLogOfTwoLinearPowersBySubstitution: 3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_01/ProofsRules017To021OfLinearPowerAndPowerOfLinearInLogOfTwoLinearPowersBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 3.2.1 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule021LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule021LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule021LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule021LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule020LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule020LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule020LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule020LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[b, f], Multiply[-1, a, g], Multiply[-1, Add[Multiply[d, f], Multiply[-1, c, g]], x]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, p], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], Or[GtQ[p, 0], LtQ[m, -1]]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, 1]], Power[Multiply[g, Power[b, -1]], m]], Subst[Int[Multiply[Power[x, m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, p], EqQ[Add[Multiply[b, f], Multiply[-1, a, g]], 0], Or[GtQ[p, 0], LtQ[m, -1]]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, 1]], Power[Multiply[g, Power[b, -1]], m]], Subst[Int[Multiply[Power[x, m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, p], EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0], Or[GtQ[p, 0], LtQ[m, -1]]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, 1]], Power[Multiply[g, Power[d, -1]], m]], Subst[Int[Multiply[Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```

### 3.2.1 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `EqQ[Add[n, mn], 0]`; `IntegerQ[n]`; `NeQ[n, 0]`; `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `IntegerQ[m]`; `EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, A, B, n}, x], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[m, p], EqQ[Add[Multiply[d, f], Multiply[-1, c, g]], 0], Or[GtQ[p, 0], LtQ[m, -1]]}
result:     Star[Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], Add[m, 1]], Power[Multiply[g, Power[d, -1]], m]], Subst[Int[Multiply[Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Add[m, 2]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]
```
