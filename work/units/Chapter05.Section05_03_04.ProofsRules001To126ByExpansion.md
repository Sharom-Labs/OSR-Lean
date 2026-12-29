# Chapter05.Section05_03_04.ProofsRules001To126ByExpansion: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules001To126ByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 5.3.4 #123 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.76).

```
pattern:    Int[Multiply[Atanh[u_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, u]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, u]]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #123 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule123ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.76).

```
pattern:    Int[Multiply[Atanh[u_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, u]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, u]]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #125 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.76).

```
pattern:    Int[Multiply[Atanh[u_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, u]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, u]]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #125 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule125ArctanhOfFunctionTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.76).

```
pattern:    Int[Multiply[Atanh[u_], Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, u]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, u]]], Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #124 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.74).

```
pattern:    Int[Multiply[Acoth[u_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[-1, 1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #124 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule124ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.74).

```
pattern:    Int[Multiply[Acoth[u_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[-1, 1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #126 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.74).

```
pattern:    Int[Multiply[Acoth[u_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[-1, 1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #126 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule126ArccothOfFunctionTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.74).

```
pattern:    Int[Multiply[Acoth[u_], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Power[u, 2], Multiply[-1, Power[Add[1, Multiply[-1, 2, ImaginaryI, Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]]], 2]]], 0]}
result:     Add[Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Log[SimplifyIntegrand[Add[1, Multiply[-1, 1, Power[u, -1]]], x]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```
