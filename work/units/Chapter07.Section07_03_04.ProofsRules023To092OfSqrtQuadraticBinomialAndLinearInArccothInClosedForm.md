# Chapter07.Section07_03_04.ProofsRules023To092OfSqrtQuadraticBinomialAndLinearInArccothInClosedForm: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules023To092OfSqrtQuadraticBinomialAndLinearInArccothInClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 7.3.4 #92 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 - c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.64).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[d, 0]}
result:     Add[Multiply[-2, Power[Sqrt[d], -1], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Atanh[Multiply[Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]]], Multiply[b, Power[Sqrt[d], -1], PolyLog[2, Multiply[-1, Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]]], Multiply[-1, b, Power[Sqrt[d], -1], PolyLog[2, Multiply[Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]]]]
```

### 7.3.4 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 - c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.6).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[d, 0]}
result:     Add[Multiply[-2, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Atan[Multiply[Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[-1, ImaginaryI, b, PolyLog[2, Multiply[-1, ImaginaryI, Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[ImaginaryI, b, PolyLog[2, Multiply[ImaginaryI, Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]]]
```

### 7.3.4 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 - c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.56).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[d, 0]}
result:     Add[Multiply[-2, Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Atan[Multiply[Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[-1, ImaginaryI, b, PolyLog[2, Multiply[-1, ImaginaryI, Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[ImaginaryI, b, PolyLog[2, Multiply[ImaginaryI, Sqrt[Add[1, Multiply[-1, c, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]]]
```
