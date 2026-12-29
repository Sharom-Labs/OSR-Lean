# Chapter01.Section01_02_02_02.ProofsSymbolicExponents: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.2.2 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.56).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, m, p}, x], Not[IntegerQ[p]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.2 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule006XPowerTimesQuarticPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.56).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, m, p}, x], Not[IntegerQ[p]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.2 #44 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule044LinearPowerTimesPowerOfQuarticTrinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.5).

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[a., Multiply[b., Power[v_, 2]], Multiply[c., Power[v_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, Multiply[2, 2]]]], p]], x], x, v]]
```
