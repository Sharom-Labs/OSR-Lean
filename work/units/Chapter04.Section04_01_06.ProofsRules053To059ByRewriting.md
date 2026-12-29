# Chapter04.Section04_01_06.ProofsRules053To059ByRewriting: 4.1.6 (a+b cos+c sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_06/ProofsRules053To059ByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.6 #58 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting`. Current proof: `OSR.Rubi.rubi04_01_06Rule058SecPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real`.
- Review: `EqQ[Add[m, n], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.6 #13, `OSR.Rubi.rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_real` in `OSR.Rubi.Chapter04.Section04_01_06.ProofsHalfAngleTangent` (similarity 0.54).
  Reason: The formula holds exactly for these parameters. f(d, e) and e are in denominators of the new integral's substitution and of the result, so without them the formula has no value. The derivative of the result is 1/(a + b cos(d + e x) - a sin(d + e x)), which is the integrand only if a + c = 0.

```
pattern:    Int[Multiply[Power[sec[Add[d., Multiply[e., x_]]], n.], Power[Add[a., Multiply[b., sec[Add[d., Multiply[e., x_]]]], Multiply[c., tan[Add[d., Multiply[e., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[m, n], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Sec[Add[d, Multiply[e, x]]], n], Power[Add[b, Multiply[a, Cos[Add[d, Multiply[e, x]]]], Multiply[c, Sin[Add[d, Multiply[e, x]]]]], n], Power[Power[Add[a, Multiply[b, Sec[Add[d, Multiply[e, x]]]], Multiply[c, Tan[Add[d, Multiply[e, x]]]]], n], -1]], Int[Multiply[1, Power[Power[Add[b, Multiply[a, Cos[Add[d, Multiply[e, x]]]], Multiply[c, Sin[Add[d, Multiply[e, x]]]]], n], -1]], x]]
```

### 4.1.6 #59 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting`. Current proof: `OSR.Rubi.rubi04_01_06Rule059CscPowerTimesPowerOfLinearInCscAndCotRewriting_holds_real`.
- Review: `EqQ[Add[m, n], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.6 #13, `OSR.Rubi.rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_real` in `OSR.Rubi.Chapter04.Section04_01_06.ProofsHalfAngleTangent` (similarity 0.52).
  Reason: The formula holds exactly for these parameters. f(d, e) and e are in denominators of the new integral's substitution and of the result, so without them the formula has no value. The derivative of the result is 1/(a + b cos(d + e x) - a sin(d + e x)), which is the integrand only if a + c = 0.

```
pattern:    Int[Multiply[Power[csc[Add[d., Multiply[e., x_]]], n.], Power[Add[a., Multiply[b., csc[Add[d., Multiply[e., x_]]]], Multiply[c., cot[Add[d., Multiply[e., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[m, n], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Csc[Add[d, Multiply[e, x]]], n], Power[Add[b, Multiply[a, Sin[Add[d, Multiply[e, x]]]], Multiply[c, Cos[Add[d, Multiply[e, x]]]]], n], Power[Power[Add[a, Multiply[b, Csc[Add[d, Multiply[e, x]]]], Multiply[c, Cot[Add[d, Multiply[e, x]]]]], n], -1]], Int[Multiply[1, Power[Power[Add[b, Multiply[a, Sin[Add[d, Multiply[e, x]]]], Multiply[c, Cos[Add[d, Multiply[e, x]]]]], n], -1]], x]]
```
