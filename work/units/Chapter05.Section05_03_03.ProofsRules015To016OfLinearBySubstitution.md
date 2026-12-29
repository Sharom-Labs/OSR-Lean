# Chapter05.Section05_03_03.ProofsRules015To016OfLinearBySubstitution: 5.3.3 (d+e x)^m (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_03/ProofsRules015To016OfLinearBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.3 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders`. Current proof: `OSR.Rubi.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_real`.
- Review: `RationalQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved at every rational order.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[k, Multiply[-1, 1]]], Add[a, Multiply[b, Atan[Multiply[c, Power[x, Multiply[k, n]]]]]], Power[Add[d, Multiply[e, Power[x, k]]], -1]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.3 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders`. Current proof: `OSR.Rubi.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_complex`.
- Review: `RationalQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved at every rational order.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[k, Multiply[-1, 1]]], Add[a, Multiply[b, Atan[Multiply[c, Power[x, Multiply[k, n]]]]]], Power[Add[d, Multiply[e, Power[x, k]]], -1]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.3 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders`. Current proof: `OSR.Rubi.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_real`.
- Review: `RationalQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved at every rational order.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[k, Multiply[-1, 1]]], Add[a, Multiply[b, Acot[Multiply[c, Power[x, Multiply[k, n]]]]]], Power[Add[d, Multiply[e, Power[x, k]]], -1]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```

### 5.3.3 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders`. Current proof: `OSR.Rubi.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_complex`.
- Review: `RationalQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved at every rational order.
- Closest exact range: 1.1.2.7 #33, `OSR.Rubi.rubi01_01_02_07Rule033SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Star[k, Subst[Int[Multiply[Power[x, Add[k, Multiply[-1, 1]]], Add[a, Multiply[b, Acot[Multiply[c, Power[x, Multiply[k, n]]]]]], Power[Add[d, Multiply[e, Power[x, k]]], -1]], x], x, Power[x, Multiply[1, Power[k, -1]]]]]]
```
