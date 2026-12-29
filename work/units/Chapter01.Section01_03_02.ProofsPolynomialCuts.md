# Chapter01.Section01_03_02.ProofsPolynomialCuts: 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p

File: `OSR/Rubi/Chapter01/Section01_03_02/ProofsPolynomialCuts.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.3.2 #1 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_03_02Rule001FunctionTimesPolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_02Rule001FunctionTimesPolynomialPowerRewriting_holds_complex`.
- Review: `EqQ[Expon[Px, x], 4]`; `NeQ[Coeff[Px, x, 4], 0]`; `EqQ[Coeff[Px, x, 0], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.3.2 #16, `OSR.Rubi.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsSubstitutions` (similarity 0.26).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[u., Power[Px_, p_]], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 4], EqQ[Coeff[Px, x, 0], 0], Not[IntegerQ[p]]}
result:     With[{Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]], Set[e, Coeff[Px, x, 4]]}, Star[Multiply[Power[Px, FracPart[p]], Power[Multiply[Power[x, FracPart[p]], Power[Add[b, Multiply[c, x], Multiply[d, Power[x, 2]], Multiply[e, Power[x, 3]]], FracPart[p]]], -1]], Int[Multiply[u, Power[x, p], Power[Add[b, Multiply[c, x], Multiply[d, Power[x, 2]], Multiply[e, Power[x, 3]]], p]], x]]]
```
