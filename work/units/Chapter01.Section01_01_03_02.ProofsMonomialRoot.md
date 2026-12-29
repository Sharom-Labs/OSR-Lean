# Chapter01.Section01_01_03_02.ProofsMonomialRoot: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsMonomialRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.3.2 #111 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `Not[IntegerQ[n]]`; `GtQ[c, 0]`; `NeQ[q, 0]`; `Or[IntegerQ[m], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[Multiply[c., Power[x_, q_]], n_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p, q}, x], Not[RationalQ[n]]}
result:     Subst[Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[c, n], Power[x, Multiply[n, q]]]], p]], x], Power[x, Multiply[n, q]], Multiply[Power[Multiply[c, Power[x, q]], n], Power[Power[c, n], -1]]]
```

### 1.1.3.2 #109 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule109XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[n, q]]`; `Not[IntegerQ[n]]`; `NeQ[q, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[Multiply[c., Power[x_, q_]], n_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p, q}, x], IntegerQ[Multiply[n, q]], NeQ[x, Power[Multiply[c, Power[x, q]], Multiply[1, Power[q, -1]]]]}
result:     Star[Multiply[Power[Multiply[d, x], Add[m, 1]], Power[Multiply[d, Power[Power[Multiply[c, Power[x, q]], Multiply[1, Power[q, -1]]], Add[m, 1]]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, Multiply[n, q]]]], p]], x], x, Power[Multiply[c, Power[x, q]], Multiply[1, Power[q, -1]]]]]
```

### 1.1.3.2 #110 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `RationalQ[n]`; `Not[IntegerQ[n]]`; `GtQ[c, 0]`; `Or[Not[IntegerQ[q]], IntegerQ[Multiply[Add[q, 1], Power[2, -1]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[Multiply[c., Power[x_, q_]], n_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p, q}, x], FractionQ[n]}
result:     With[{Set[k, Denominator[n]]}, Subst[Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[c, n], Power[x, Multiply[n, q]]]], p]], x], Power[x, Multiply[1, Power[k, -1]]], Multiply[Power[Multiply[c, Power[x, q]], Multiply[1, Power[k, -1]]], Power[Multiply[Power[c, Multiply[1, Power[k, -1]]], Power[Power[x, Multiply[1, Power[k, -1]]], Add[q, Multiply[-1, 1]]]], -1]]]]
```
