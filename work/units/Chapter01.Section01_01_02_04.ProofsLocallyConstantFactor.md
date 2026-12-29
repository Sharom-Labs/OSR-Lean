# Chapter01.Section01_01_02_04.ProofsLocallyConstantFactor: 1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_04/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.2.4 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `NeQ[Multiply[b, d], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #65, `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsSymbolicExponents` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, 2]]], FracPart[p]], Power[Add[c, Multiply[d, Power[x, 2]]], FracPart[p]], Power[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 4]]], FracPart[p]], -1]], Int[Multiply[Power[Multiply[e, x], m], Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 4]]], p]], x]]
```

### 1.1.2.4 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `NeQ[Multiply[b, d], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, 2]]], FracPart[p]], Power[Add[c, Multiply[d, Power[x, 2]]], FracPart[p]], Power[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 4]]], FracPart[p]], -1]], Int[Multiply[Power[Multiply[e, x], m], Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 4]]], p]], x]]
```

### 1.1.2.4 #12 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.52).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Multiply[b., Power[x_, 2.0]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], q.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, m, p, q}, x], Or[IntegerQ[m], GtQ[e, 0]]}
result:     Star[Multiply[Power[e, m], Power[b, IntPart[p]], Power[Multiply[b, Power[x, 2]], FracPart[p]], Power[Power[x, Multiply[2, FracPart[p]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[2, p]]], Power[Add[c, Multiply[d, Power[x, 2]]], q]], x]]
```
