# Chapter01.Section01_01_01_01.ProofsRules009To013OfFunctionByRewriting: 1.1.1.1 (a+b x)^m

File: `OSR/Rubi/Chapter01/Section01_01_01_01/ProofsRules009To013OfFunctionByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.1.1.1 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, m, r, s}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p]], x]]
```

### 1.1.1.1 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, m, r, s}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p]], x]]
```

### 1.1.1.1 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.1.3 #37, `OSR.Rubi.rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRootSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, m, r, s, t}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]]], p]], x]]
```

### 1.1.1.1 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.1.3 #37, `OSR.Rubi.rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRootSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, m, r, s, t}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]]], p]], x]]
```

### 1.1.1.1 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.2.2 #18, `OSR.Rubi.rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules018To024WithPowersOfXAndQuadraticBinomial` (similarity 0.68).

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]], Multiply[d., Power[x_, q.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, r, s, t, q}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], PosQ[Add[q, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]], Multiply[d, Power[x, Add[q, Multiply[-1, r]]]]], p]], x]]
```

### 1.1.1.1 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The proof needs that p is an integer. Over ℝ the formula also holds for other values where the integrand is defined only for x > 0.
- Closest exact range: 1.1.2.2 #18, `OSR.Rubi.rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules018To024WithPowersOfXAndQuadraticBinomial` (similarity 0.68).

```
pattern:    Int[Multiply[u., Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]], Multiply[c., Power[x_, t.]], Multiply[d., Power[x_, q.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, r, s, t, q}, x], IntegerQ[p], Or[IntegerQ[Multiply[p, r]], GtQ[e, 0]], PosQ[Add[s, Multiply[-1, r]]], PosQ[Add[t, Multiply[-1, r]]], PosQ[Add[q, Multiply[-1, r]]]}
result:     Star[Multiply[1, Power[Power[e, Multiply[p, r]], -1]], Int[Multiply[u, Power[Multiply[e, x], Add[m, Multiply[p, r]]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]], Multiply[c, Power[x, Add[t, Multiply[-1, r]]]], Multiply[d, Power[x, Add[q, Multiply[-1, r]]]]], p]], x]]
```
