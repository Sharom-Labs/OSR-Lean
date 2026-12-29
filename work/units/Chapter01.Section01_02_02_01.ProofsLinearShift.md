# Chapter01.Section01_02_02_01.ProofsLinearShift: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsLinearShift.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.1 #19 (later list), real — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_01UnreleasedRule019PolynomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_01UnreleasedRule019PolynomialPowerSubstitution_holds_real`.
- Review: `EqQ[Expon[P4, x], 4]`; `NeQ[Coeff[P4, x, 4], 0]`; `EqQ[Add[Power[Coeff[P4, x, 3], 3], Multiply[-1, 4, Coeff[P4, x, 2], Coeff[P4, x, 3], Coeff[P4, x, 4]], Multiply[8, Coeff[P4, x, 1], Power[Coeff[P4, x, 4], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs a polynomial with this degree, and denominators that are not 0.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.5).

```
pattern:    Int[Power[P4_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[P4, x, 4], NeQ[p, 2], NeQ[p, 3]}
result:     With[{Set[a, Coeff[P4, x, 0]], Set[b, Coeff[P4, x, 1]], Set[c, Coeff[P4, x, 2]], Set[d, Coeff[P4, x, 3]], Set[e, Coeff[P4, x, 4]]}, Condition[Subst[Int[SimplifyIntegrand[Power[Add[a, Multiply[Power[d, 4], Power[Multiply[256, Power[e, 3]], -1]], Multiply[-1, b, d, Power[Multiply[8, e], -1]], Multiply[Add[c, Multiply[-1, 3, Power[d, 2], Power[Multiply[8, e], -1]]], Power[x, 2]], Multiply[e, Power[x, 4]]], p], x], x], x, Add[Multiply[d, Power[Multiply[4, e], -1]], x]], And[EqQ[Add[Power[d, 3], Multiply[-1, 4, c, d, e], Multiply[8, b, Power[e, 2]]], 0], NeQ[d, 0]]]]
```

### 1.2.2.1 #19 (later list), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_01UnreleasedRule019PolynomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_01UnreleasedRule019PolynomialPowerSubstitution_holds_complex`.
- Review: `EqQ[Expon[P4, x], 4]`; `NeQ[Coeff[P4, x, 4], 0]`; `EqQ[Add[Power[Coeff[P4, x, 3], 3], Multiply[-1, 4, Coeff[P4, x, 2], Coeff[P4, x, 3], Coeff[P4, x, 4]], Multiply[8, Coeff[P4, x, 1], Power[Coeff[P4, x, 4], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs a polynomial with this degree, and denominators that are not 0.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.5).

```
pattern:    Int[Power[P4_, p_], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[P4, x, 4], NeQ[p, 2], NeQ[p, 3]}
result:     With[{Set[a, Coeff[P4, x, 0]], Set[b, Coeff[P4, x, 1]], Set[c, Coeff[P4, x, 2]], Set[d, Coeff[P4, x, 3]], Set[e, Coeff[P4, x, 4]]}, Condition[Subst[Int[SimplifyIntegrand[Power[Add[a, Multiply[Power[d, 4], Power[Multiply[256, Power[e, 3]], -1]], Multiply[-1, b, d, Power[Multiply[8, e], -1]], Multiply[Add[c, Multiply[-1, 3, Power[d, 2], Power[Multiply[8, e], -1]]], Power[x, 2]], Multiply[e, Power[x, 4]]], p], x], x], x, Add[Multiply[d, Power[Multiply[4, e], -1]], x]], And[EqQ[Add[Power[d, 3], Multiply[-1, 4, c, d, e], Multiply[8, b, Power[e, 2]]], 0], NeQ[d, 0]]]]
```
