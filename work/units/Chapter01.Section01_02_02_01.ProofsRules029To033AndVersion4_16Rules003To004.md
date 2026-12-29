# Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsRules029To033AndVersion4_16Rules003To004.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.1 #33 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_real`.
- Review: `GeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions a ≠ 0 and b ≠ 0 come from RUBI's pattern only. The conditions on c and b^2 - 4 a c can't be weaker: over ℝ, for c > 0 the root of -c has no value, and for b^2 - 4 a c < 0 the other root has none. Over ℂ, let U and V be the arguments of the two roots in the residual integral, and S that of the root in the integrand, so U V = -4 c S and U + V = 2 √(b^2 - 4 a c). The formula can hold for all x only if the roots of U and V change sign exactly where the root of S does: S < 0 wherever U < 0. This gives c < 0 and √(b^2 - 4 a c) ≥ 0.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.58).

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[2, Sqrt[Multiply[-1, c]]], Int[Multiply[1, Power[Multiply[Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.2.1 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_01Rule033OneOverSqrtQuarticTrinomialRewriting_holds_complex`.
- Review: `GeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions a ≠ 0 and b ≠ 0 come from RUBI's pattern only. The conditions on c and b^2 - 4 a c can't be weaker: over ℝ, for c > 0 the root of -c has no value, and for b^2 - 4 a c < 0 the other root has none. Over ℂ, let U and V be the arguments of the two roots in the residual integral, and S that of the root in the integrand, so U V = -4 c S and U + V = 2 √(b^2 - 4 a c). The formula can hold for all x only if the roots of U and V change sign exactly where the root of S does: S < 0 wherever U < 0. This gives c < 0 and √(b^2 - 4 a c) ≥ 0.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.58).

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[2, Sqrt[Multiply[-1, c]]], Int[Multiply[1, Power[Multiply[Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```
