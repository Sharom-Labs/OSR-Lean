# Chapter01.Section01_03_01.ProofsPolynomialReductions: 1.3.1 u (a+b x+c x^2+d x^3)^p

File: `OSR/Rubi/Chapter01/Section01_03_01/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.3.1 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_01Rule009PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule009PolynomialPowerRewriting_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[Power[Coeff[Px, x, 2], 2], Multiply[-1, 3, Coeff[Px, x, 1], Coeff[Px, x, 3]]], 0]`; `IntegerQ[p]`; `EqQ[Add[Multiply[Power[Coeff[Px, x, 1], 2], Power[Coeff[Px, x, 2], 2]], Multiply[-1, 4, Coeff[Px, x, 0], Power[Coeff[Px, x, 2], 3]], Multiply[-1, 4, Power[Coeff[Px, x, 1], 3], Coeff[Px, x, 3]], Multiply[18, Coeff[Px, x, 0], Coeff[Px, x, 1], Coeff[Px, x, 2], Coeff[Px, x, 3]], Multiply[-1, 27, Power[Coeff[Px, x, 0], 2], Power[Coeff[Px, x, 3], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.2 #37, `OSR.Rubi.rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules035To038BySubstitution` (similarity 0.56).

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 3], IntegerQ[p]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[1, Power[Multiply[Power[4, p], Power[Add[Power[c, 2], Multiply[-1, 3, b, d]], Multiply[3, p]]], -1]], Int[Multiply[Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], x]], And[EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 4, a, Power[c, 3]], Multiply[-1, 4, Power[b, 3], d], Multiply[18, a, b, c, d], Multiply[-1, 27, Power[a, 2], Power[d, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, 3, b, d]], 0]]]]
```

### 1.3.1 #9 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_03_01Rule009PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule009PolynomialPowerRewriting_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[Power[Coeff[Px, x, 2], 2], Multiply[-1, 3, Coeff[Px, x, 1], Coeff[Px, x, 3]]], 0]`; `IntegerQ[p]`; `EqQ[Add[Multiply[Power[Coeff[Px, x, 1], 2], Power[Coeff[Px, x, 2], 2]], Multiply[-1, 4, Coeff[Px, x, 0], Power[Coeff[Px, x, 2], 3]], Multiply[-1, 4, Power[Coeff[Px, x, 1], 3], Coeff[Px, x, 3]], Multiply[18, Coeff[Px, x, 0], Coeff[Px, x, 1], Coeff[Px, x, 2], Coeff[Px, x, 3]], Multiply[-1, 27, Power[Coeff[Px, x, 0], 2], Power[Coeff[Px, x, 3], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.52).

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Px, x, 3], IntegerQ[p]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[1, Power[Multiply[Power[4, p], Power[Add[Power[c, 2], Multiply[-1, 3, b, d]], Multiply[3, p]]], -1]], Int[Multiply[Power[Add[Power[c, 3], Multiply[-1, 4, b, c, d], Multiply[9, a, Power[d, 2]], Multiply[d, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], p], Power[Add[Multiply[b, c], Multiply[-1, 9, a, d], Multiply[2, Add[Power[c, 2], Multiply[-1, 3, b, d]], x]], Multiply[2, p]]], x]], And[EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 4, a, Power[c, 3]], Multiply[-1, 4, Power[b, 3], d], Multiply[18, a, b, c, d], Multiply[-1, 27, Power[a, 2], Power[d, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, 3, b, d]], 0]]]]
```

### 1.3.1 #6 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_03_01Rule006PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule006PolynomialPowerRewriting_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Coeff[Px, x, 3], 0]`; `IntegerQ[p]`; `EqQ[Add[Multiply[Coeff[Px, x, 1], Coeff[Px, x, 2]], Multiply[-1, Coeff[Px, x, 0], Coeff[Px, x, 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.51).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {PolyQ[Px, x, 3], IntegerQ[p]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[1, Power[Power[d, p], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], p], Power[Add[b, Multiply[d, Power[x, 2]]], p]], x]], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]]]
```

### 1.3.1 #6 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_03_01Rule006PolynomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_03_01Rule006PolynomialPowerRewriting_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Coeff[Px, x, 3], 0]`; `IntegerQ[p]`; `EqQ[Add[Multiply[Coeff[Px, x, 1], Coeff[Px, x, 2]], Multiply[-1, Coeff[Px, x, 0], Coeff[Px, x, 3]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.51).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Px_, p_], x_symbol]
Rubi tests: {PolyQ[Px, x, 3], IntegerQ[p]}
result:     With[{Set[a, Coeff[Px, x, 0]], Set[b, Coeff[Px, x, 1]], Set[c, Coeff[Px, x, 2]], Set[d, Coeff[Px, x, 3]]}, Condition[Star[Multiply[1, Power[Power[d, p], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], p], Power[Add[b, Multiply[d, Power[x, 2]]], p]], x]], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]]]
```
