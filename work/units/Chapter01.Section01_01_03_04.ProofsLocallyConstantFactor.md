# Chapter01.Section01_01_03_04.ProofsLocallyConstantFactor: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.4 #80 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p_], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p, q}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[q]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[q]]], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[d, Multiply[c, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, q]]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q]], x]]
```

### 1.1.3.4 #70 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p.], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p, q}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[q]], Not[IntegerQ[p]]}
result:     Multiply[Power[x, Multiply[n, FracPart[q]]], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[d, Multiply[c, Power[x, n]]], FracPart[q]], -1], Int[Multiply[Power[x, Add[m, Multiply[-1, n, q]]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q]], x]]
```
