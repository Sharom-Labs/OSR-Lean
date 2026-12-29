# Chapter01.Section01_01_03_01.ProofsQuotientByRoot: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsQuotientByRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.3.1 #33 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule033BinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[n]`; `Not[IntegerQ[p]]`; `IntegerQ[Add[p, Multiply[1, Power[n, -1]]]]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some integers p, where no root is needed.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (same family).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[n, 0], LtQ[-1, p, 0], NeQ[p, Multiply[-1, Power[2, -1]]], IntegerQ[Add[p, Multiply[1, Power[n, -1]]]]}
result:     Star[Power[a, Add[p, Multiply[1, Power[n, -1]]]], Subst[Int[Multiply[1, Power[Power[Add[1, Multiply[-1, b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]], 1]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]]
```

### 1.1.3.1 #34 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule034BinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[n]`; `Not[IntegerQ[p]]`; `Or[IntegerQ[Add[p, Multiply[1, Power[n, -1]]]], GtQ[a, 0]]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some integers p, where no root is needed; for a < 0 there are the variants _both_signs (over ℝ) and _off_cut (over ℂ).
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (same family).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[n, 0], LtQ[-1, p, 0], NeQ[p, Multiply[-1, Power[2, -1]]], LtQ[Denominator[Add[p, Multiply[1, Power[n, -1]]]], Denominator[p]]}
result:     Star[Multiply[Power[Multiply[a, Power[Add[a, Multiply[b, Power[x, n]]], -1]], Add[p, Multiply[1, Power[n, -1]]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]]]]], Subst[Int[Multiply[1, Power[Power[Add[1, Multiply[-1, b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]], 1]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]]
```

### 1.1.3.1 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_01Rule033BinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule033BinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[n]`; `Not[IntegerQ[p]]`; `IntegerQ[Add[p, Multiply[1, Power[n, -1]]]]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some integers p, where no root is needed.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (similarity 0.59).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[n, 0], LtQ[-1, p, 0], NeQ[p, Multiply[-1, Power[2, -1]]], IntegerQ[Add[p, Multiply[1, Power[n, -1]]]]}
result:     Star[Power[a, Add[p, Multiply[1, Power[n, -1]]]], Subst[Int[Multiply[1, Power[Power[Add[1, Multiply[-1, b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]], 1]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]]
```

### 1.1.3.1 #34 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_01Rule034BinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule034BinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[n]`; `Not[IntegerQ[p]]`; `Or[IntegerQ[Add[p, Multiply[1, Power[n, -1]]]], GtQ[a, 0]]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some integers p, where no root is needed; for a < 0 there are the variants _both_signs (over ℝ) and _off_cut (over ℂ).
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (similarity 0.58).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[n, 0], LtQ[-1, p, 0], NeQ[p, Multiply[-1, Power[2, -1]]], LtQ[Denominator[Add[p, Multiply[1, Power[n, -1]]]], Denominator[p]]}
result:     Star[Multiply[Power[Multiply[a, Power[Add[a, Multiply[b, Power[x, n]]], -1]], Add[p, Multiply[1, Power[n, -1]]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]]]]], Subst[Int[Multiply[1, Power[Power[Add[1, Multiply[-1, b, Power[x, n]]], Add[p, Multiply[1, Power[n, -1]], 1]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]]
```
