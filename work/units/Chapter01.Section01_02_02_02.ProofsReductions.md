# Chapter01.Section01_02_02_02.ProofsReductions: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.2.2 #3 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[m, Multiply[4, p], 5], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[4, p], 5], 0], LtQ[p, -1]}
result:     Add[Multiply[2, Power[Multiply[d, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[d, Add[m, 3], Add[Multiply[2, a], Multiply[b, Power[x, 2]]]], -1]], Multiply[-1, Power[Multiply[d, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, a, d, Add[m, 3], Add[p, 1]], -1]]]
```

### 1.2.2.2 #3 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[m, Multiply[4, p], 5], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], EqQ[Add[m, Multiply[4, p], 5], 0], LtQ[p, -1]}
result:     Add[Multiply[2, Power[Multiply[d, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[d, Add[m, 3], Add[Multiply[2, a], Multiply[b, Power[x, 2]]]], -1]], Multiply[-1, Power[Multiply[d, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, a, d, Add[m, 3], Add[p, 1]], -1]]]
```

### 1.2.2.2 #2 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_real`.
- Review: `EqQ[Add[m, Multiply[2, p], -1], 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.54).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, m, p}, x], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], Multiply[-1, 1]], 0]}
result:     Multiply[Power[d, 3], Power[Multiply[d, x], Add[m, Multiply[-1, 3]]], Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]]
```

### 1.2.2.2 #2 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[m, Multiply[2, p], -1], 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.54).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, m, p}, x], Not[IntegerQ[p]], EqQ[Add[m, Multiply[2, p], Multiply[-1, 1]], 0]}
result:     Multiply[Power[d, 3], Power[Multiply[d, x], Add[m, Multiply[-1, 3]]], Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]]
```
