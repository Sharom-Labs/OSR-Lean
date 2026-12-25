# Chapter01.Section01_01_02_07.ProofsRule039LinearPowerTimesQuadraticBinomialPowerClosedForm: 1.1.2.7 (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_07/ProofsRule039LinearPowerTimesQuadraticBinomialPowerClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.7 #39 `rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.2.7 #39, `OSR.Rubi.rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRule039LinearPowerTimesQuadraticBinomialPowerClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, n, p}, x], EqQ[Add[n, Multiply[2, p], 2], 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, b], 2]]}, Multiply[Add[q, Multiply[-1, b, x]], Power[Add[c, Multiply[d, x]], Add[n, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[Add[n, 1], Add[Multiply[b, c], Multiply[d, q]], Power[Multiply[Add[Multiply[b, c], Multiply[d, q]], Add[q, Multiply[b, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, d, q]], Add[Multiply[-1, q], Multiply[b, x]]], -1]], p]], -1], Hypergeometric2F1[Add[n, 1], Multiply[-1, p], Add[n, 2], Multiply[2, b, q, Add[c, Multiply[d, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, d, q]], Add[q, Multiply[-1, b, x]]], -1]]]]]
```
