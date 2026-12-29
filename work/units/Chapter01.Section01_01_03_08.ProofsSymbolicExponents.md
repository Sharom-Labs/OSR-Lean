# Chapter01.Section01_01_03_08.ProofsSymbolicExponents: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.3.8 #29 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule029LinearPowerTimesPolynomialInLinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[u_, m.], Pq_, Power[Add[a_, Multiply[b., Power[v_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n, p}, x], LinearPairQ[u, v, x], PolyQ[Pq, Power[v, n]]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coeff[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], SubstFor[v, Pq, x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x], x, v]]
```
