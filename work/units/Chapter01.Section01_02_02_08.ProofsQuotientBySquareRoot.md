# Chapter01.Section01_02_02_08.ProofsQuotientBySquareRoot: 1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_08/ProofsQuotientBySquareRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.8 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 6]], Multiply[a, Power[e, 4], Add[Multiply[13, c, Power[d, 2]], Multiply[b, Power[e, 2]]]]], 0]`; `EqQ[Add[Multiply[Power[b, 2], Power[e, 4]], Multiply[-1, 12, c, Power[d, 2], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]`; `EqQ[Add[Multiply[4, A, c, d, e], Multiply[B, Add[Multiply[2, c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]`; `NeQ[A, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.3.2 #16, `OSR.Rubi.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsSubstitutions` (similarity 0.79).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., x_]], Power[Multiply[Add[d_, Multiply[e., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Multiply[B, d], Multiply[-1, A, e]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 6]], Multiply[a, Power[e, 4], Add[Multiply[13, c, Power[d, 2]], Multiply[b, Power[e, 2]]]]], 0], EqQ[Add[Multiply[Power[b, 2], Power[e, 4]], Multiply[-1, 12, c, Power[d, 2], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0], EqQ[Add[Multiply[4, A, c, d, e], Multiply[B, Add[Multiply[2, c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]}
result:     Star[Multiply[-1, Power[A, 2], Add[Multiply[B, d], Multiply[A, e]], Power[e, -1]], Subst[Int[Multiply[1, Power[Add[Multiply[6, Power[A, 3], B, d], Multiply[3, Power[A, 4], e], Multiply[-1, a, e, Power[x, 2]]], -1]], x], x, Multiply[Power[Add[A, Multiply[B, x]], 2], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]]]]
```

### 1.2.2.8 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], Power[d, 6]], Multiply[a, Power[e, 4], Add[Multiply[13, c, Power[d, 2]], Multiply[b, Power[e, 2]]]]], 0]`; `EqQ[Add[Multiply[Power[b, 2], Power[e, 4]], Multiply[-1, 12, c, Power[d, 2], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]`; `EqQ[Add[Multiply[4, A, c, d, e], Multiply[B, Add[Multiply[2, c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]`; `NeQ[A, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters.
- Closest exact range: 1.3.2 #16, `OSR.Rubi.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsSubstitutions` (similarity 0.79).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., x_]], Power[Multiply[Add[d_, Multiply[e., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Multiply[B, d], Multiply[-1, A, e]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 6]], Multiply[a, Power[e, 4], Add[Multiply[13, c, Power[d, 2]], Multiply[b, Power[e, 2]]]]], 0], EqQ[Add[Multiply[Power[b, 2], Power[e, 4]], Multiply[-1, 12, c, Power[d, 2], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0], EqQ[Add[Multiply[4, A, c, d, e], Multiply[B, Add[Multiply[2, c, Power[d, 2]], Multiply[-1, b, Power[e, 2]]]]], 0]}
result:     Star[Multiply[-1, Power[A, 2], Add[Multiply[B, d], Multiply[A, e]], Power[e, -1]], Subst[Int[Multiply[1, Power[Add[Multiply[6, Power[A, 3], B, d], Multiply[3, Power[A, 4], e], Multiply[-1, a, e, Power[x, 2]]], -1]], x], x, Multiply[Power[Add[A, Multiply[B, x]], 2], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]]]]
```
