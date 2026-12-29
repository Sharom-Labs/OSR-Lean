# Chapter05.Section05_03_04.ProofsRules045To143ByExpansion: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules045To143ByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.4 #143 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #46, `OSR.Rubi.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.81).

```
pattern:    Int[Multiply[Log[Multiply[d., Power[x_, m.]]], Acot[Multiply[c., Power[x_, n.]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, d, m, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[-1, ImaginaryI, Power[Multiply[c, Power[x, n]], -1]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[ImaginaryI, Power[Multiply[c, Power[x, n]], -1]]]], Power[x, -1]], x]]]]
```

### 5.3.4 #142 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #45, `OSR.Rubi.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Log[Multiply[d., Power[x_, m.]]], Atan[Multiply[c., Power[x_, n.]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, d, m, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[d, Power[x, m]]], Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[x, -1]], x]]]]
```
