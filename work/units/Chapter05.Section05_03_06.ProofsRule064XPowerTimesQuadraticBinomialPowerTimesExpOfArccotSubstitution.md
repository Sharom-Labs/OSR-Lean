# Chapter05.Section05_03_06.ProofsRule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution: 5.3.6 Exponentials of inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_06/ProofsRule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.6 #64 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `IntegerQ[m]`; `IntegerQ[p]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], IntegerQ[m], LeQ[3, m, Multiply[-2, Add[p, 1]]], IntegerQ[p]}
result:     Star[Multiply[-1, Power[c, p], Power[Power[a, Add[m, 1]], -1]], Subst[Int[Multiply[Power[E, Multiply[n, x]], Power[Cot[x], Add[m, Multiply[2, Add[p, 1]]]], Power[Power[Cos[x], Multiply[2, Add[p, 1]]], -1]], x], x, Acot[Multiply[a, x]]]]
```

### 5.3.6 #64 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution`. Current proof: `OSR.Rubi.rubi05_03_06Rule064XPowerTimesQuadraticBinomialPowerTimesExpOfArccotSubstitution_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `IntegerQ[m]`; `IntegerQ[p]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], IntegerQ[m], LeQ[3, m, Multiply[-2, Add[p, 1]]], IntegerQ[p]}
result:     Star[Multiply[-1, Power[c, p], Power[Power[a, Add[m, 1]], -1]], Subst[Int[Multiply[Power[E, Multiply[n, x]], Power[Cot[x], Add[m, Multiply[2, Add[p, 1]]]], Power[Power[Cos[x], Multiply[2, Add[p, 1]]], -1]], x], x, Acot[Multiply[a, x]]]]
```
