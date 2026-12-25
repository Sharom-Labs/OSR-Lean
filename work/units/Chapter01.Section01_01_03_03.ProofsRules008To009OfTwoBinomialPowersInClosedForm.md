# Chapter01.Section01_01_03_03.ProofsRules008To009OfTwoBinomialPowersInClosedForm: 1.1.3.3 (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_03/ProofsRules008To009OfTwoBinomialPowersInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.3 #8 `rubi01_01_03_03Rule008TwoBinomialPowersClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule008TwoBinomialPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_03_03Rule008TwoBinomialPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.3.3 #8, `OSR.Rubi.rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules008To009OfTwoBinomialPowersInClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, n, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[n, Add[p, q, 1]], 1], 0], ILtQ[p, 0]}
result:     Multiply[Power[a, p], x, Power[Multiply[Power[c, Add[p, 1]], Power[Add[c, Multiply[d, Power[x, n]]], Multiply[1, Power[n, -1]]]], -1], Hypergeometric2F1[Multiply[1, Power[n, -1]], Multiply[-1, p], Add[1, Multiply[1, Power[n, -1]]], Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, n], Power[Multiply[a, Add[c, Multiply[d, Power[x, n]]]], -1]]]]
```

### 1.1.3.3 #9 `rubi01_01_03_03Rule009TwoBinomialPowersClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule009TwoBinomialPowersClosedForm_holds_complex_integer_exponents`, `rubi01_01_03_03Rule009TwoBinomialPowersClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 1.1.3.3 #9, `OSR.Rubi.rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules008To009OfTwoBinomialPowersInClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, n, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[n, Add[p, q, 1]], 1], 0]}
result:     Multiply[x, Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Multiply[c, Power[Multiply[c, Add[a, Multiply[b, Power[x, n]]], Power[Multiply[a, Add[c, Multiply[d, Power[x, n]]]], -1]], p], Power[Add[c, Multiply[d, Power[x, n]]], Add[Multiply[1, Power[n, -1]], p]]], -1], Hypergeometric2F1[Multiply[1, Power[n, -1]], Multiply[-1, p], Add[1, Multiply[1, Power[n, -1]]], Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, n], Power[Multiply[a, Add[c, Multiply[d, Power[x, n]]]], -1]]]]
```
