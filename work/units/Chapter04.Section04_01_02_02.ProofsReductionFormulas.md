# Chapter04.Section04_01_02_02.ProofsReductionFormulas: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsReductionFormulas.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 4.1.2.2 #62 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[IGtQ[m, 0], IntegersQ[Multiply[2, m], Multiply[2, n]]], Not[Less[m, -1]], LtQ[n, -1], Or[LtQ[n, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, d, f, Add[n, 1]], -1]], Multiply[-1, b, Add[m, n, 2], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Multiply[Power[a, 2], Power[d, 2], f, Add[n, 1], Add[n, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[d, 2], Add[n, 1], Add[n, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Simp[Add[Multiply[Power[a, 2], n, Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, m, Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

### 4.1.2.2 #62 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[IGtQ[m, 0], IntegersQ[Multiply[2, m], Multiply[2, n]]], Not[Less[m, -1]], LtQ[n, -1], Or[LtQ[n, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, d, f, Add[n, 1]], -1]], Multiply[-1, b, Add[m, n, 2], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Multiply[Power[a, 2], Power[d, 2], f, Add[n, 1], Add[n, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[d, 2], Add[n, 1], Add[n, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Simp[Add[Multiply[Power[a, 2], n, Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, m, Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

### 4.1.2.2 #60 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[Multiply[2, m], Multiply[2, n]], LtQ[m, -1], Not[LtQ[n, -1]], Or[LtQ[m, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, Power[b, 2], d, f, Add[m, 1]], -1]], Multiply[Add[Multiply[Power[a, 2], Add[n, Multiply[-1, m], 1]], Multiply[-1, Power[b, 2], Add[m, n, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[Power[a, 2], Power[b, 2], d, f, Add[m, 1], Add[m, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[b, 2], Add[m, 1], Add[m, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Simp[Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, Add[m, 2], Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 2], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

### 4.1.2.2 #60 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, 2], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 4], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[Multiply[2, m], Multiply[2, n]], LtQ[m, -1], Not[LtQ[n, -1]], Or[LtQ[m, -2], EqQ[Add[m, n, 4], 0]]}
result:     Add[Multiply[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[a, Power[b, 2], d, f, Add[m, 1]], -1]], Multiply[Add[Multiply[Power[a, 2], Add[n, Multiply[-1, m], 1]], Multiply[-1, Power[b, 2], Add[m, n, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[Power[a, 2], Power[b, 2], d, f, Add[m, 1], Add[m, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[a, 2], Power[b, 2], Add[m, 1], Add[m, 2]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Simp[Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 3]], Multiply[a, b, Add[m, 2], Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 2], Add[n, 2], Add[n, 3]], Multiply[-1, Power[b, 2], Add[m, n, 2], Add[m, n, 4]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]]
```

### 4.1.2.2 #65 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[Add[m, n, 5], 0]`; `NeQ[Add[m, n, 6], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (similarity 0.59).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 6], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[Multiply[2, m], Multiply[2, n]], NeQ[n, -1], NeQ[n, -2], NeQ[Add[m, n, 5], 0], NeQ[Add[m, n, 6], 0], Not[IGtQ[m, 0]]}
result:     Add[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[a, d, f, Add[n, 1]], -1]], Multiply[-1, b, Add[m, n, 2], Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[Power[a, 2], Power[d, 2], f, Add[n, 1], Add[n, 2]], -1]], Multiply[-1, a, Add[n, 5], Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 3]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[Power[b, 2], Power[d, 3], f, Add[m, n, 5], Add[m, n, 6]], -1]], Multiply[Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 4]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, Power[d, 4], f, Add[m, n, 6]], -1]], Star[Multiply[1, Power[Multiply[Power[a, 2], Power[b, 2], Power[d, 2], Add[n, 1], Add[n, 2], Add[m, n, 5], Add[m, n, 6]], -1]], Int[Multiply[Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Simp[Add[Multiply[Power[a, 4], Add[n, 1], Add[n, 2], Add[n, 3], Add[n, 5]], Multiply[-1, Power[a, 2], Power[b, 2], Add[n, 2], Add[Multiply[2, n], 1], Add[m, n, 5], Add[m, n, 6]], Multiply[Power[b, 4], Add[m, n, 2], Add[m, n, 3], Add[m, n, 5], Add[m, n, 6]], Multiply[a, b, m, Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 5], Add[m, n, 6]]], Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 4], Add[n, 1], Add[n, 2], Add[4, n], Add[n, 5]], Multiply[Power[b, 4], Add[m, n, 2], Add[m, n, 4], Add[m, n, 5], Add[m, n, 6]], Multiply[-1, Power[a, 2], Power[b, 2], Add[n, 1], Add[n, 2], Add[m, n, 5], Add[Multiply[2, n], Multiply[2, m], 13]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]
```

### 4.1.2.2 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[Add[m, n, 5], 0]`; `NeQ[Add[m, n, 6], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #64, `OSR.Rubi.rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules063To064OfCosFourthPowerAndSinPowerAndPowerOfLinearInSinByReduction` (similarity 0.59).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], 6], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[Multiply[2, m], Multiply[2, n]], NeQ[n, -1], NeQ[n, -2], NeQ[Add[m, n, 5], 0], NeQ[Add[m, n, 6], 0], Not[IGtQ[m, 0]]}
result:     Add[Multiply[Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[a, d, f, Add[n, 1]], -1]], Multiply[-1, b, Add[m, n, 2], Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[Power[a, 2], Power[d, 2], f, Add[n, 1], Add[n, 2]], -1]], Multiply[-1, a, Add[n, 5], Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 3]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[Power[b, 2], Power[d, 3], f, Add[m, n, 5], Add[m, n, 6]], -1]], Multiply[Cos[Add[e, Multiply[f, x]]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 4]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, Power[d, 4], f, Add[m, n, 6]], -1]], Star[Multiply[1, Power[Multiply[Power[a, 2], Power[b, 2], Power[d, 2], Add[n, 1], Add[n, 2], Add[m, n, 5], Add[m, n, 6]], -1]], Int[Multiply[Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Add[n, 2]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Simp[Add[Multiply[Power[a, 4], Add[n, 1], Add[n, 2], Add[n, 3], Add[n, 5]], Multiply[-1, Power[a, 2], Power[b, 2], Add[n, 2], Add[Multiply[2, n], 1], Add[m, n, 5], Add[m, n, 6]], Multiply[Power[b, 4], Add[m, n, 2], Add[m, n, 3], Add[m, n, 5], Add[m, n, 6]], Multiply[a, b, m, Add[Multiply[Power[a, 2], Add[n, 1], Add[n, 2]], Multiply[-1, Power[b, 2], Add[m, n, 5], Add[m, n, 6]]], Sin[Add[e, Multiply[f, x]]]], Multiply[-1, Add[Multiply[Power[a, 4], Add[n, 1], Add[n, 2], Add[4, n], Add[n, 5]], Multiply[Power[b, 4], Add[m, n, 2], Add[m, n, 4], Add[m, n, 5], Add[m, n, 6]], Multiply[-1, Power[a, 2], Power[b, 2], Add[n, 1], Add[n, 2], Add[m, n, 5], Add[Multiply[2, n], Multiply[2, m], 13]]], Power[Sin[Add[e, Multiply[f, x]]], 2]]], x]], x]]]
```
