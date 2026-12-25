# Chapter04.Section04_01_02_02.ProofsLocallyConstantFactor: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.2 #21 `rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real_integer_exponents`, `rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.2.2 #21, `OSR.Rubi.rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where g cos(e + f x) is not 0 or a negative real number and c + d sin(e + f x) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[FractionQ[m], Not[FractionQ[n]]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[c, IntPart[m]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Multiply[Power[g, Multiply[2, IntPart[m]]], Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Multiply[2, FracPart[m]]]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```
