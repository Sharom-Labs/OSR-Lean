# Chapter01.Section01_02_01_01.ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedForm: 1.2.1.1 (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_01/ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.1 #19 `rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm_holds_complex_integer_exponents`, `rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.2.1.1 #19, `OSR.Rubi.rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[Multiply[4, p]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Multiply[-1, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[q, Add[p, 1], Power[Multiply[Add[q, Multiply[-1, b], Multiply[-1, 2, c, x]], Power[Multiply[2, q], -1]], Add[p, 1]]], -1], Hypergeometric2F1[Multiply[-1, p], Add[p, 1], Add[p, 2], Multiply[Add[b, q, Multiply[2, c, x]], Power[Multiply[2, q], -1]]]]]
```

### 1.2.1.1 #24 `rubi01_02_01_01Rule024QuadraticPowerClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_01Rule024QuadraticPowerClosedForm_holds_complex_integer_exponents`, `rubi01_02_01_01Rule024QuadraticPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.2.1.1 #24, `OSR.Rubi.rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
conditions: {FreeQ[{a, b, c, p}, x], Not[IntegerQ[Multiply[4, p]]], Not[IntegerQ[Multiply[3, p]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Multiply[-1, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[q, Add[p, 1], Power[Multiply[Add[q, Multiply[-1, b], Multiply[-1, 2, c, x]], Power[Multiply[2, q], -1]], Add[p, 1]]], -1], Hypergeometric2F1[Multiply[-1, p], Add[p, 1], Add[p, 2], Multiply[Add[b, q, Multiply[2, c, x]], Power[Multiply[2, q], -1]]]]]
```
