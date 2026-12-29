# Chapter04.Section04_01_00_01.ProofsRules026To028OfSinPowerAndSecPower: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsRules026To028OfSinPowerAndSecPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.0.1 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors`. Current proof: `OSR.Rubi.rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter04.Section04_01_00_01.ProofsRules026To028OfSinPowerAndSecPower.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 1.2.1.3 #65, `OSR.Rubi.rubi01_02_01_03Version4_16Rule065LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., sec[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], IntegerQ[Add[m, Multiply[-1, 1, Power[2, -1]]]], IntegerQ[Add[n, Multiply[-1, 1, Power[2, -1]]]]}
result:     Star[Multiply[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], n], Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], n]], Int[Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], m], Power[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], n], -1]], x]]
```
