# Chapter01.Section01_02_02_07.ProofsSquareSubstitution: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsSquareSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.2.7 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Px is a polynomial.
- Closest exact range: 1.2.2.7 #5, `OSR.Rubi.rubi01_02_02_07Rule005QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.63).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[x_, Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], PolyQ[Px, Power[x, 2]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[ReplaceAll[Px, Rule[x, Sqrt[x]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.7 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Px is a polynomial.
- Closest exact range: 1.2.2.7 #5, `OSR.Rubi.rubi01_02_02_07Rule005QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.63).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[x_, Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], PolyQ[Px, Power[x, 2]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[ReplaceAll[Px, Rule[x, Sqrt[x]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.7 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Px is a polynomial.
- Closest exact range: 1.2.2.7 #6, `OSR.Rubi.rubi01_02_02_07Rule006QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[x_, Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], PolyQ[Px, Power[x, 2]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[ReplaceAll[Px, Rule[x, Sqrt[x]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.7 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs only that Px is a polynomial.
- Closest exact range: 1.2.2.7 #6, `OSR.Rubi.rubi01_02_02_07Rule006QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[x_, Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], PolyQ[Px, Power[x, 2]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[ReplaceAll[Px, Rule[x, Sqrt[x]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```
