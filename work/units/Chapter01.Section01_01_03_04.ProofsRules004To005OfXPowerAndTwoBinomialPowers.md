# Chapter01.Section01_01_03_04.ProofsRules004To005OfXPowerAndTwoBinomialPowers: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsRules004To005OfXPowerAndTwoBinomialPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.4 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_real`.
- Review: `IntegerQ[p]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p and q are integers. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.63).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[p, q], NegQ[n]}
result:     Int[Multiply[Power[x, Add[m, Multiply[n, Add[p, q]]]], Power[Add[b, Multiply[a, Power[x, Multiply[-1, n]]]], p], Power[Add[d, Multiply[c, Power[x, Multiply[-1, n]]]], q]], x]
```

### 1.1.3.4 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `IntegerQ[p]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p and q are integers. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.63).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegersQ[p, q], NegQ[n]}
result:     Int[Multiply[Power[x, Add[m, Multiply[n, Add[p, q]]]], Power[Add[b, Multiply[a, Power[x, Multiply[-1, n]]]], p], Power[Add[d, Multiply[c, Power[x, Multiply[-1, n]]]], q]], x]
```
