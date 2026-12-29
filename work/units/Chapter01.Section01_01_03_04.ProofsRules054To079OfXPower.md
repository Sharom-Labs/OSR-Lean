# Chapter01.Section01_01_03_04.ProofsRules054To079OfXPower: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsRules054To079OfXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.4 #79 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_real`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.51).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p.], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x], EqQ[mn, Multiply[-1, n]], IntegerQ[q], Or[PosQ[n], Not[IntegerQ[p]]]}
result:     Int[Multiply[Power[x, Add[m, Multiply[-1, n, q]]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q]], x]
```

### 1.1.3.4 #79 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.51).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n.]]], p.], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x], EqQ[mn, Multiply[-1, n]], IntegerQ[q], Or[PosQ[n], Not[IntegerQ[p]]]}
result:     Int[Multiply[Power[x, Add[m, Multiply[-1, n, q]]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q]], x]
```
