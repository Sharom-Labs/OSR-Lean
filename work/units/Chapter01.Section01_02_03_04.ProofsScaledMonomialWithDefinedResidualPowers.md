# Chapter01.Section01_02_03_04.ProofsScaledMonomialWithDefinedResidualPowers: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsScaledMonomialWithDefinedResidualPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 1.2.3.4 #84 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], FractionQ[n]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #84 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule084XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], FractionQ[n]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule014XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule013XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #83 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], FractionQ[n]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #83 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule083XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], FractionQ[n]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #79 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.2.4 #65, `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsSymbolicExponents` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #87 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.2.4 #65, `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsSymbolicExponents` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[RationalQ[n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #80 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #80 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #88 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], Not[RationalQ[n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #88 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule088XPowerTimesTwoBinomialPowersRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], Not[RationalQ[n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #79 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule079XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #87 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule087XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedResidualPowers_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], Or[IntegerQ[m], GtQ[f, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: With x = f = −1, n = n2 = 0, m = 1/2, k[m] = 1 and all other parameters equal to 1, the input is defined but x^m in the residual integrand has no value.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.66).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[RationalQ[n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
