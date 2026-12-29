# Chapter01.Section01_03_04.ProofsQuotientBySquareRoot: 1.3.4 P(x) Q(x)^p

File: `OSR/Rubi/Chapter01/Section01_03_04/ProofsQuotientBySquareRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.3.4 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution_holds_real`.
- Review: `NeQ[Coeff[v[Power[x, 2]], x, 0], 0]`; `EqQ[Expon[v, x], 2]`; `EqQ[Add[Multiply[Coeff[v[Power[x, 2]], x, 4], d], Multiply[Coeff[v[Power[x, 2]], x, 0], e]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Sqrt[v_], Power[Add[d_, Multiply[e., Power[x_, 4]]], -1]], x_symbol]
Rubi tests: {FreeQ[{d, e}, x], PolyQ[v, Power[x, 2], 2]}
result:     With[{Set[a, Coeff[v, x, 0]], Set[b, Coeff[v, x, 2]], Set[c, Coeff[v, x, 4]]}, Condition[Star[Multiply[a, Power[d, -1]], Subst[Int[Multiply[1, Power[Add[1, Multiply[-1, 2, b, Power[x, 2]], Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[x, 4]]], -1]], x], x, Multiply[x, Power[Sqrt[v], -1]]]], And[EqQ[Add[Multiply[c, d], Multiply[a, e]], 0], PosQ[Multiply[a, c]]]]]
```

### 1.3.4 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_03_04Rule011SqrtOfPolynomialInXSquaredOverQuarticBinomialSubstitution_holds_complex`.
- Review: `NeQ[Coeff[v[Power[x, 2]], x, 0], 0]`; `EqQ[Expon[v, x], 2]`; `EqQ[Add[Multiply[Coeff[v[Power[x, 2]], x, 4], d], Multiply[Coeff[v[Power[x, 2]], x, 0], e]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Sqrt[v_], Power[Add[d_, Multiply[e., Power[x_, 4]]], -1]], x_symbol]
Rubi tests: {FreeQ[{d, e}, x], PolyQ[v, Power[x, 2], 2]}
result:     With[{Set[a, Coeff[v, x, 0]], Set[b, Coeff[v, x, 2]], Set[c, Coeff[v, x, 4]]}, Condition[Star[Multiply[a, Power[d, -1]], Subst[Int[Multiply[1, Power[Add[1, Multiply[-1, 2, b, Power[x, 2]], Multiply[Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[x, 4]]], -1]], x], x, Multiply[x, Power[Sqrt[v], -1]]]], And[EqQ[Add[Multiply[c, d], Multiply[a, e]], 0], PosQ[Multiply[a, c]]]]]
```
