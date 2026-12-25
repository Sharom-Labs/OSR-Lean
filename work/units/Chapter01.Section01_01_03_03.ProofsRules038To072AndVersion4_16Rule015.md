# Chapter01.Section01_01_03_03.ProofsRules038To072AndVersion4_16Rule015: 1.1.3.3 (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_03/ProofsRules038To072AndVersion4_16Rule015.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.3 #39 `rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution_holds_complex_integer_exponents`, `rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.3 #39, `OSR.Rubi.rubi01_01_03_03Rule039FourthRootOfQuarticBinomialOverQuarticBinomialSubstitutionCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsAbsoluteRoots` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[1, Power[4, -1]]], Power[Add[c_, Multiply[d., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[a, Multiply[b, Power[x, 4]]], -1]]]], Subst[Int[Multiply[1, Power[Multiply[Sqrt[Add[1, Multiply[-1, b, Power[x, 4]]]], Add[c, Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, 4]]]], -1]], x], x, Multiply[x, Power[Power[Add[a, Multiply[b, Power[x, 4]]], Multiply[1, Power[4, -1]]], -1]]]]
```
