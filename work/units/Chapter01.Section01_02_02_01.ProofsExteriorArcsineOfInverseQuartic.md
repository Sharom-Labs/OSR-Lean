# Chapter01.Section01_02_02_01.ProofsExteriorArcsineOfInverseQuartic: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsExteriorArcsineOfInverseQuartic.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.1 #39 `rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.2.2.1 #39, `OSR.Rubi.rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsExteriorArcsineOfInverseQuartic` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Condition[Multiply[Sqrt[Add[1, Multiply[Add[b, q], Power[x, 2], Power[Multiply[2, a], -1]]]], Sqrt[Add[1, Multiply[Add[b, Multiply[-1, q]], Power[x, 2], Power[Multiply[2, a], -1]]]], Power[Multiply[Rt[Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticF[Asin[Multiply[Rt[Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]], 2], x]], Multiply[Add[b, Multiply[-1, q]], Power[Add[b, q], -1]]]], And[NegQ[Multiply[Add[b, q], Power[a, -1]]], Not[And[NegQ[Multiply[Add[b, Multiply[-1, q]], Power[a, -1]]], SimplerSqrtQ[Multiply[-1, Add[b, Multiply[-1, q]], Power[Multiply[2, a], -1]], Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]]]]]]]]
```
