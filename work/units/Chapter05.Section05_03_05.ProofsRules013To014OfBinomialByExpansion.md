# Chapter05.Section05_03_05.ProofsRules013To014OfBinomialByExpansion: 5.3.5 u (a+b arctan(c+d x))^p

File: `OSR/Rubi/Chapter05/Section05_03_05/ProofsRules013To014OfBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.5 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[a, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.5 #14, `OSR.Rubi.rubi07_03_05Rule014ArccothOfLinearOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_05.ProofsRules007To014` (similarity 0.94).

```
pattern:    Int[Multiply[Acot[Add[a_, Multiply[b., x_]]], Power[Add[c_, Multiply[d., Power[x_, n.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], RationalQ[n]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[Add[Multiply[-1, ImaginaryI], a, Multiply[b, x]], Power[Add[a, Multiply[b, x]], -1]]], Power[Add[c, Multiply[d, Power[x, n]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Multiply[Add[ImaginaryI, a, Multiply[b, x]], Power[Add[a, Multiply[b, x]], -1]]], Power[Add[c, Multiply[d, Power[x, n]]], -1]], x]]]]
```

### 5.3.5 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[a, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.5 #13, `OSR.Rubi.rubi07_03_05Rule013ArctanhOfLinearOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_05.ProofsRules007To014` (similarity 0.93).

```
pattern:    Int[Multiply[Atan[Add[a_, Multiply[b., x_]]], Power[Add[c_, Multiply[d., Power[x_, n.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], RationalQ[n]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, ImaginaryI, a], Multiply[-1, ImaginaryI, b, x]]], Power[Add[c, Multiply[d, Power[x, n]]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[ImaginaryI, a], Multiply[ImaginaryI, b, x]]], Power[Add[c, Multiply[d, Power[x, n]]], -1]], x]]]]
```
