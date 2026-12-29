# Chapter01.Section01_01_03_03.ProofsQuotientByRoot: 1.1.3.3 (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_03/ProofsQuotientByRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.3 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[n, p], 1], 0]`; `IntegerQ[n]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula was not looked at for an n that is no integer.
- Closest exact range: 1.1.3.3 #17, `OSR.Rubi.rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules017To022` (similarity 0.74).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs n < 0 as well; integration.rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[n, p], 1], 0], IntegerQ[n]}
result:     Subst[Int[Multiply[1, Power[Add[c, Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, n]]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]
```

### 1.1.3.3 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[n, p], 1], 0]`; `IntegerQ[n]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula was not looked at for an n that is no integer.
- Closest exact range: 1.1.3.3 #17, `OSR.Rubi.rubi01_01_03_03Rule017BinomialOverBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules017To022` (similarity 0.74).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs n < 0 as well; integration.rubi01_01_03_03Rule017BinomialOverBinomialReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[n, p], 1], 0], IntegerQ[n]}
result:     Subst[Int[Multiply[1, Power[Add[c, Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, n]]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[n, -1]]], -1]]]
```
