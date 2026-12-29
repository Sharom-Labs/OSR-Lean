# Chapter05.Section05_03_07.ProofsRules003To075ByExpansion: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules003To075ByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

7 open tasks, easiest first.
### 5.3.7 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule008ArccotOfLinearInExpExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule008ArccotOfLinearInExpExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #8, `OSR.Rubi.rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules008To020` (similarity 0.95).

```
pattern:    Int[Acot[Add[a., Multiply[b., Power[f_, Add[c., Multiply[d., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Log[Add[1, Multiply[-1, ImaginaryI, Power[Add[a, Multiply[b, Power[f, Add[c, Multiply[d, x]]]]], -1]]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Log[Add[1, Multiply[ImaginaryI, Power[Add[a, Multiply[b, Power[f, Add[c, Multiply[d, x]]]]], -1]]]], x]]]]
```

### 5.3.7 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule004ArccotOfBinomialOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule004ArccotOfBinomialOverXExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #46, `OSR.Rubi.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.93).

```
pattern:    Int[Multiply[Acot[Add[a., Multiply[b., Power[x_, n_]]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, ImaginaryI, Power[Add[a, Multiply[b, Power[x, n]]], -1]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[ImaginaryI, Power[Add[a, Multiply[b, Power[x, n]]], -1]]]], Power[x, -1]], x]]]]
```

### 5.3.7 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule003ArctanOfBinomialOverXExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule003ArctanOfBinomialOverXExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #45, `OSR.Rubi.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.92).

```
pattern:    Int[Multiply[Atan[Add[a., Multiply[b., Power[x_, n_]]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, ImaginaryI, a], Multiply[-1, ImaginaryI, b, Power[x, n]]]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[ImaginaryI, a], Multiply[ImaginaryI, b, Power[x, n]]]], Power[x, -1]], x]]]]
```

### 5.3.7 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #10, `OSR.Rubi.rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules008To020` (similarity 0.9).

```
pattern:    Int[Multiply[Power[x_, m.], Acot[Add[a., Multiply[b., Power[f_, Add[c., Multiply[d., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f}, x], IntegerQ[m], Greater[m, 0]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[x, m], Log[Add[1, Multiply[-1, ImaginaryI, Power[Add[a, Multiply[b, Power[f, Add[c, Multiply[d, x]]]]], -1]]]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[x, m], Log[Add[1, Multiply[ImaginaryI, Power[Add[a, Multiply[b, Power[f, Add[c, Multiply[d, x]]]]], -1]]]]], x]]]]
```

### 5.3.7 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #45, `OSR.Rubi.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.88).

```
pattern:    Int[Multiply[Power[x_, m.], Atan[Add[a., Multiply[b., Power[f_, Add[c., Multiply[d., x_]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f}, x], IntegerQ[m], Greater[m, 0]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[x, m], Log[Add[1, Multiply[-1, ImaginaryI, a], Multiply[-1, ImaginaryI, b, Power[f, Add[c, Multiply[d, x]]]]]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Power[x, m], Log[Add[1, Multiply[ImaginaryI, a], Multiply[ImaginaryI, b, Power[f, Add[c, Multiply[d, x]]]]]]], x]]]]
```

### 5.3.7 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule007ArctanOfLinearInExpExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule007ArctanOfLinearInExpExpansion_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #45, `OSR.Rubi.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.87).

```
pattern:    Int[Atan[Add[a., Multiply[b., Power[f_, Add[c., Multiply[d., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f}, x]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Log[Add[1, Multiply[-1, ImaginaryI, a], Multiply[-1, ImaginaryI, b, Power[f, Add[c, Multiply[d, x]]]]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Log[Add[1, Multiply[ImaginaryI, a], Multiply[ImaginaryI, b, Power[f, Add[c, Multiply[d, x]]]]]], x]]]]
```

### 5.3.7 #75 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion`. Current proof: `OSR.Rubi.rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion_holds_complex`.
- Review: `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #140, `OSR.Rubi.rubi05_03_04Rule140ArctanOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Atan[v_], Log[w_], Power[Add[a., Multiply[b., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], LinearQ[v, x], LinearQ[w, x], EqQ[Simplify[D[Multiply[v, Power[Add[a, Multiply[b, x]], -1]], x]], 0], EqQ[Simplify[D[Multiply[w, Power[Add[a, Multiply[b, x]], -1]], x]], 0]}
result:     Add[Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[-1, ImaginaryI, v]]], Log[w], Power[Add[a, Multiply[b, x]], -1]], x]], Multiply[-1, Star[Multiply[ImaginaryI, Power[2, -1]], Int[Multiply[Log[Add[1, Multiply[ImaginaryI, v]]], Log[w], Power[Add[a, Multiply[b, x]], -1]], x]]]]
```
