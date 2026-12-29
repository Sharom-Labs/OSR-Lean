# Chapter01.Section01_01_02_07.ProofsReciprocalQuadratic: 1.1.2.7 (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_07/ProofsReciprocalQuadratic.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.2.7 #57 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[n]`; `NeQ[d, 0]`; `Or[IntegerQ[p], GtQ[b, 0]]`; `Or[IntegerQ[p], GtQ[0, Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]]]]]`; `IntegerQ[Multiply[2, p]]`; `Defined[Rt[Multiply[Multiply[-1, a], Power[b, -1]], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For the other parameters see the variants with absolute values and off the branch cuts.
- Closest exact range: 1.1.2.7 #62, `OSR.Rubi.rubi01_01_02_07Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsHalfRoot` (similarity 0.6).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], ILtQ[n, -1], NegQ[Multiply[a, Power[b, -1]]]}
result:     With[{Set[q, Rt[Multiply[-1, a, Power[b, -1]], 2]]}, Star[Multiply[-1, Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[1, Power[Add[c, Multiply[d, x]], -1]], Multiply[2, p]], Power[Multiply[d, Power[Add[1, Multiply[-1, Add[c, Multiply[-1, d, q]], Power[Add[c, Multiply[d, x]], -1]]], p], Power[Add[1, Multiply[-1, Add[c, Multiply[d, q]], Power[Add[c, Multiply[d, x]], -1]]], p]], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, Add[c, Multiply[-1, d, q]], x]], p], Power[Add[1, Multiply[-1, Add[c, Multiply[d, q]], x]], p], Power[Power[x, Add[n, Multiply[2, p], 2]], -1]], x], x, Multiply[1, Power[Add[c, Multiply[d, x]], -1]]]]]
```
