# Chapter01.Section01_04_01.ProofsPolynomialReductions: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.4.1 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[Add[n, Multiply[-1, m]]]`; `GtQ[Add[n, Multiply[-1, m]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #81, `OSR.Rubi.rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules073To082WithPowersOfLinear` (similarity 0.69).

```
pattern:    Int[Multiply[Px_, Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n}, x], PolyQ[Px, x], IGtQ[p, 1], IGtQ[Add[n, Multiply[-1, m]], 0], NeQ[Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], 0]}
result:     Add[Multiply[Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Add[Px, Multiply[-1, Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, m], Multiply[-1, 1]]]]], Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.4.1 #21 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #113, `OSR.Rubi.rubi05_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts` (similarity 0.55).

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Px, x], IGtQ[p, 1], IGtQ[n, 1], NeQ[Coeff[Px, x, Add[n, Multiply[-1, 1]]], 0], NeQ[Px, Multiply[Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], Not[MatchQ[Px, Condition[Multiply[Qx., Power[Add[c_, Multiply[d., Power[x, m_]]], q_]], And[And[And[And[And[FreeQ[{c, d}, x], PolyQ[Qx, x]], IGtQ[q, 1]], IGtQ[m, 1]], NeQ[Coeff[Multiply[Qx, Power[Add[a, Multiply[b, Power[x, n]]], p]], x, Add[m, Multiply[-1, 1]]], 0]], GtQ[Multiply[m, q], Multiply[n, p]]]]]]}
result:     Add[Multiply[Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Add[Px, Multiply[-1, Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.4.1 #22 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[Add[n, Multiply[-1, m]]]`; `GtQ[Add[n, Multiply[-1, m]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.4).

```
pattern:    Int[Multiply[Px_, Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n}, x], PolyQ[Px, x], IGtQ[p, 1], IGtQ[Add[n, Multiply[-1, m]], 0], NeQ[Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], 0]}
result:     Add[Multiply[Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Add[Px, Multiply[-1, Coeff[Px, x, Add[n, Multiply[-1, m], Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, m], Multiply[-1, 1]]]]], Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.4.1 #21 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.24).

```
pattern:    Int[Multiply[Px_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Px, x], IGtQ[p, 1], IGtQ[n, 1], NeQ[Coeff[Px, x, Add[n, Multiply[-1, 1]]], 0], NeQ[Px, Multiply[Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], Not[MatchQ[Px, Condition[Multiply[Qx., Power[Add[c_, Multiply[d., Power[x, m_]]], q_]], And[And[And[And[And[FreeQ[{c, d}, x], PolyQ[Qx, x]], IGtQ[q, 1]], IGtQ[m, 1]], NeQ[Coeff[Multiply[Qx, Power[Add[a, Multiply[b, Power[x, n]]], p]], x, Add[m, Multiply[-1, 1]]], 0]], GtQ[Multiply[m, q], Multiply[n, p]]]]]]}
result:     Add[Multiply[Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Add[Px, Multiply[-1, Coeff[Px, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```
