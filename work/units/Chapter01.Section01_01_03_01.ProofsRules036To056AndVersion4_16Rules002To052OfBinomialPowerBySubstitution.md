# Chapter01.Section01_01_03_01.ProofsRules036To056AndVersion4_16Rules002To052OfBinomialPowerBySubstitution: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsRules036To056AndVersion4_16Rules002To052OfBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.3.1 #39 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule039BinomialPowerSubstitutionNondegenerate_holds_real`.
- Review: `EqQ[Add[Multiply[1, Power[n, -1]], p], 0]`; `NeQ[a, 0]`; `NeQ[n, 0]`; `Or[Or[Or[IntegerQ[Multiply[n, Power[2, -1]]], Not[IntegerQ[n]]], IntegerQ[p]], GtQ[0, a]]`; `Or[Or[Or[IntegerQ[Multiply[n, Power[2, -1]]], Not[IntegerQ[n]]], IntegerQ[p]], GtQ[b, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the theorem `rule39_nondegenerate_range` describes the unchanged formula over its whole domain. The AbsoluteValueForm also covers the points where the substituted base is negative and p is nonintegral.
- Closest exact range: 1.1.3.1 #13, `OSR.Rubi.rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (similarity 0.58).

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, n, p}, x], EqQ[Add[Multiply[1, Power[n, -1]], p], 0]}
result:     Star[Multiply[x, Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Multiply[Power[x, n], Power[Add[a, Multiply[b, Power[x, n]]], -1]], p], Power[n, -1]], Subst[Int[Multiply[1, Power[Multiply[Power[x, Add[p, 1]], Add[1, Multiply[-1, b, x]]], -1]], x], x, Multiply[Power[x, n], Power[Add[a, Multiply[b, Power[x, n]]], -1]]]]
```
