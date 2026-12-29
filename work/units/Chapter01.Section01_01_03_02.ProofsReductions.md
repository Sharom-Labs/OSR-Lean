# Chapter01.Section01_01_03_02.ProofsReductions: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.3.2 #94 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_02Rule094XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule094XPowerTimesTwoBinomialPowersReduction_holds_real`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[n, 0]`; `NeQ[a2, 0]`; `NeQ[b2, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, n}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], LtQ[p, -1]}
result:     Add[Multiply[-1, Power[Multiply[c, x], Add[m, 1]], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, 1]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, 1]], Power[Multiply[2, a1, a2, c, n, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, n, Add[p, 1]], 1], Power[Multiply[2, a1, a2, n, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, 1]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, 1]]], x]]]
```

### 1.1.3.2 #94 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_02Rule094XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule094XPowerTimesTwoBinomialPowersReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[n, 0]`; `NeQ[a2, 0]`; `NeQ[b2, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, n}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], LtQ[p, -1]}
result:     Add[Multiply[-1, Power[Multiply[c, x], Add[m, 1]], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, 1]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, 1]], Power[Multiply[2, a1, a2, c, n, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, n, Add[p, 1]], 1], Power[Multiply[2, a1, a2, n, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, 1]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, 1]]], x]]]
```

### 1.1.3.2 #92 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_02Rule092XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule092XPowerTimesTwoBinomialPowersReduction_holds_real`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[Add[m, Multiply[2, n, p], 1], 0]`; `NeQ[b2, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, n}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], GtQ[p, 0], NeQ[Add[m, Multiply[2, n, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[c, x], Add[m, 1]], Power[Add[a1, Multiply[b1, Power[x, n]]], p], Power[Add[a2, Multiply[b2, Power[x, n]]], p], Power[Multiply[c, Add[m, Multiply[2, n, p], 1]], -1]], Star[Multiply[2, a1, a2, n, p, Power[Add[m, Multiply[2, n, p], 1], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, Multiply[-1, 1]]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.1.3.2 #92 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_02Rule092XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule092XPowerTimesTwoBinomialPowersReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[Add[m, Multiply[2, n, p], 1], 0]`; `NeQ[b2, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, n}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], GtQ[p, 0], NeQ[Add[m, Multiply[2, n, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[c, x], Add[m, 1]], Power[Add[a1, Multiply[b1, Power[x, n]]], p], Power[Add[a2, Multiply[b2, Power[x, n]]], p], Power[Multiply[c, Add[m, Multiply[2, n, p], 1]], -1]], Star[Multiply[2, a1, a2, n, p, Power[Add[m, Multiply[2, n, p], 1], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a1, Multiply[b1, Power[x, n]]], Add[p, Multiply[-1, 1]]], Power[Add[a2, Multiply[b2, Power[x, n]]], Add[p, Multiply[-1, 1]]]], x]]]
```
