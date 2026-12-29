# Chapter01.Section01_01_04_04.ProofsLocallyConstantFactor: 1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_04/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.4.4 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_04_04.StatedLocallyConstantFactor.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m_], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, m, n, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], NeQ[n, j], IntegerQ[Simplify[Multiply[j, Power[n, -1]]]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Multiply[c, x], m], Power[Power[x, m], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.4.4 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_04_04.StatedLocallyConstantFactor.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m.], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, m, n, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], NeQ[n, j], IntegerQ[Simplify[Multiply[j, Power[n, -1]]]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[Multiply[c, x], m], Power[Power[x, m], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.4.4 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "m")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m_], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, n, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], NeQ[n, j], IntegerQ[Simplify[Multiply[j, Power[n, -1]]]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]], GtQ[Power[m, 2], 1]}
result:     Star[Multiply[Power[c, Multiply[Sign[m], Quotient[m, Sign[m]]]], Power[Multiply[c, x], Mod[m, Sign[m]]], Power[Power[x, Mod[m, Sign[m]]], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.4.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "m")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.64).

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m.], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, n, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], NeQ[n, j], IntegerQ[Simplify[Multiply[j, Power[n, -1]]]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]], RationalQ[m], GtQ[Power[m, 2], 1]}
result:     Star[Multiply[Power[c, Multiply[Sign[m], Quotient[m, Sign[m]]]], Power[Multiply[c, x], Mod[m, Sign[m]]], Power[Power[x, Mod[m, Sign[m]]], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x]]
```
