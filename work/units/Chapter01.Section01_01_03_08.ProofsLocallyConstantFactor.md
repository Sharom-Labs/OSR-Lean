# Chapter01.Section01_01_03_08.ProofsLocallyConstantFactor: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.3.8 #7 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "m")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.51).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, p}, x], PolyQ[Pq, Power[x, n]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[c, IntPart[m]], Power[Multiply[c, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.3.8 #25 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "m")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.5).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], FractionQ[n]}
result:     Star[Multiply[Power[c, IntPart[m]], Power[Multiply[c, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.3.8 #31 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[b1, 0]`; `NeQ[b2, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.5).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a1_, Multiply[b1., Power[x_, n.]]], p.], Power[Add[a2_, Multiply[b2., Power[x_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, n, p}, x], PolyQ[Pq, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], Not[And[EqQ[n, 1], LinearQ[Pq, x]]]}
result:     Star[Multiply[Power[Add[a1, Multiply[b1, Power[x, n]]], FracPart[p]], Power[Add[a2, Multiply[b2, Power[x, n]]], FracPart[p]], Power[Power[Add[Multiply[a1, a2], Multiply[b1, b2, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Power[Multiply[c, x], m], Pq, Power[Add[Multiply[a1, a2], Multiply[b1, b2, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.1.3.8 #27 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting_holds_complex`.
- Review: `Lean statement's conditions: [.int (.fn "k" (.args [(.var "m")]))]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.49).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c_, x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, p}, x], PolyQ[Pq, Power[x, n]], IntegerQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[m]], Power[Multiply[c, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Pq, Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```
