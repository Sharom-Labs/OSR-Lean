# Chapter05.Section05_03_04.ProofsRules024To092OfLinearInArccotAndProductOfXAndSqrtQuadraticBinomialInClosedForm: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules024To092OfLinearInArccotAndProductOfXAndSqrtQuadraticBinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 5.3.4 #91 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 + c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[d, 0]}
result:     Add[Multiply[-2, Power[Sqrt[d], -1], Add[a, Multiply[b, Atan[Multiply[c, x]]]], Atanh[Multiply[Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]], Multiply[ImaginaryI, b, Power[Sqrt[d], -1], PolyLog[2, Multiply[-1, Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]], Multiply[-1, ImaginaryI, b, Power[Sqrt[d], -1], PolyLog[2, Multiply[Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]]]
```

### 5.3.4 #92 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 + c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[d, 0]}
result:     Add[Multiply[-2, Power[Sqrt[d], -1], Add[a, Multiply[b, Acot[Multiply[c, x]]]], Atanh[Multiply[Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]], Multiply[-1, ImaginaryI, b, Power[Sqrt[d], -1], PolyLog[2, Multiply[-1, Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]], Multiply[ImaginaryI, b, Power[Sqrt[d], -1], PolyLog[2, Multiply[Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]]]]
```

### 5.3.4 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .gt (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 + c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.59).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[d, 0]}
result:     Add[Multiply[-2, ImaginaryI, Add[a, Multiply[b, Acot[Multiply[c, x]]]], Atan[Multiply[Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[-1, ImaginaryI, b, PolyLog[2, Multiply[-1, ImaginaryI, Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]], Multiply[ImaginaryI, b, PolyLog[2, Multiply[ImaginaryI, Sqrt[Add[1, Multiply[ImaginaryI, c, x]]], Power[Sqrt[Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]], Power[Multiply[c, Sqrt[d]], -1]]]
```
