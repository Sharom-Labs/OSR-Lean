# Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedFormPart2: 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p

File: `OSR/Rubi/Chapter01/Section01_01_01_03/ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedFormPart2.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 1.1.1.3 #56 `rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.1.3 #64, `OSR.Rubi.rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n.], Power[Add[e., Multiply[f., x_]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[m, n, p, 2], 0], ILtQ[n, 0], Or[SumSimplerQ[m, 1], Not[SumSimplerQ[p, 1]]], Not[ILtQ[m, 0]]}
result:     Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], n], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Power[Add[Multiply[b, e], Multiply[-1, a, f]], Add[n, 1]], Power[Add[e, Multiply[f, x]], Add[m, 1]]], -1], Hypergeometric2F1[Add[m, 1], Multiply[-1, n], Add[m, 2], Multiply[-1, Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]]]]
```

### 1.1.1.3 #64 `rubi01_01_01_03Rule064ThreeLinearPowersClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.1.3 #64, `OSR.Rubi.rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Add[e., Multiply[f., x_]], p_]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[m, n, p, 2], 0], ILtQ[n, 0], Or[SumSimplerQ[m, 1], Not[SumSimplerQ[p, 1]]], Not[ILtQ[m, 0]]}
result:     Multiply[Power[Add[Multiply[b, c], Multiply[-1, a, d]], n], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Power[Add[Multiply[b, e], Multiply[-1, a, f]], Add[n, 1]], Power[Add[e, Multiply[f, x]], Add[m, 1]]], -1], Hypergeometric2F1[Add[m, 1], Multiply[-1, n], Add[m, 2], Multiply[-1, Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]]]]
```

### 1.1.1.3 #57 `rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.1.3 #65, `OSR.Rubi.rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Add[e., Multiply[f., x_]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], EqQ[Add[m, n, p, 2], 0], Not[IntegerQ[n]]}
result:     Multiply[Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], Add[p, 1]], Power[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[m, 1]], -1], Power[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[c, Multiply[d, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]], Multiply[-1, n]], Hypergeometric2F1[Add[m, 1], Multiply[-1, n], Add[m, 2], Multiply[-1, Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]]]]
```

### 1.1.1.3 #65 `rubi01_01_01_03Rule065ThreeLinearPowersClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.1.3 #65, `OSR.Rubi.rubi01_01_01_03Rule065ThreeLinearPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Add[e., Multiply[f., x_]], p_]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], EqQ[Add[m, n, p, 2], 0], Not[IntegerQ[n]]}
result:     Multiply[Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], Add[p, 1]], Power[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[m, 1]], -1], Power[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[c, Multiply[d, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]], Multiply[-1, n]], Hypergeometric2F1[Add[m, 1], Multiply[-1, n], Add[m, 2], Multiply[-1, Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]], Power[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[e, Multiply[f, x]]], -1]]]]
```
