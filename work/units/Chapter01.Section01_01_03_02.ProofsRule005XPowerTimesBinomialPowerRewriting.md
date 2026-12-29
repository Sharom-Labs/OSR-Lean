# Chapter01.Section01_01_03_02.ProofsRule005XPowerTimesBinomialPowerRewriting: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsRule005XPowerTimesBinomialPowerRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.2 #5 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n}, x], IntegerQ[p], NegQ[n]}
result:     Int[Multiply[Power[x, Add[m, Multiply[n, p]]], Power[Add[b, Multiply[a, Power[x, Multiply[-1, n]]]], p]], x]
```

### 1.1.3.2 #5 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n}, x], IntegerQ[p], NegQ[n]}
result:     Int[Multiply[Power[x, Add[m, Multiply[n, p]]], Power[Add[b, Multiply[a, Power[x, Multiply[-1, n]]]], p]], x]
```
