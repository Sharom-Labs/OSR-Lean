# Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules095To104OfXPowerByRewriting: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsLocallyConstantFactorRules095To104OfXPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.4 #95 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], Or[Defined[Log[f]], Not[IntegerQ[n]]]]`; `NeQ[f, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #87, `OSR.Rubi.rubi01_01_02_08Rule087LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[RationalQ[n]], Not[IntegerQ[p]], ILtQ[q, 0]}
result:     Star[Multiply[Power[Multiply[f, x], m], Power[Power[x, m], -1]], Int[ExpandIntegrand[Multiply[Power[x, m], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], Power[Add[Multiply[d, Power[Add[Power[d, 2], Multiply[-1, Power[e, 2], Power[x, Multiply[2, n]]]], -1]], Multiply[-1, e, Power[x, n], Power[Add[Power[d, 2], Multiply[-1, Power[e, 2], Power[x, Multiply[2, n]]]], -1]]], Multiply[-1, q]], x], x]]
```

### 1.2.3.4 #104 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.66).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, mn.]]], q_], Power[Add[a., Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[p]], Not[IntegerQ[q]], PosQ[n]}
result:     Star[Multiply[Power[e, IntPart[q]], Power[x, Multiply[n, FracPart[q]]], Power[Add[d, Multiply[e, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[1, Multiply[d, Power[x, n], Power[e, -1]]], FracPart[q]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, q]]], Power[Add[1, Multiply[d, Power[x, n], Power[e, -1]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
