# Chapter01.Section01_03_04.ProofsRules012To016OfQuarticBinomialAndPolynomialInClosedForm: 1.3.4 P(x) Q(x)^p

File: `OSR/Rubi/Chapter01/Section01_03_04/ProofsRules012To016OfQuarticBinomialAndPolynomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.3.4 #12 `rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_03_04Rule012SqrtQuarticTrinomialOverQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.1 #40, `OSR.Rubi.rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm` (similarity 0.71).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], Power[Add[d_, Multiply[e., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[c, d], Multiply[a, e]], 0], NegQ[Multiply[a, c]]}
result:     With[{Set[q, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]}, Add[Multiply[-1, a, Sqrt[Add[b, q]], Power[Multiply[2, Sqrt[2], Rt[Multiply[-1, a, c], 2], d], -1], Atan[Multiply[Sqrt[Add[b, q]], x, Add[b, Multiply[-1, q], Multiply[2, c, Power[x, 2]]], Power[Multiply[2, Sqrt[2], Rt[Multiply[-1, a, c], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]]]], Multiply[a, Sqrt[Add[Multiply[-1, b], q]], Power[Multiply[2, Sqrt[2], Rt[Multiply[-1, a, c], 2], d], -1], Atanh[Multiply[Sqrt[Add[Multiply[-1, b], q]], x, Add[b, q, Multiply[2, c, Power[x, 2]]], Power[Multiply[2, Sqrt[2], Rt[Multiply[-1, a, c], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]]]]]]
```
