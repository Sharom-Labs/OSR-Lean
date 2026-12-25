# Chapter04.Section04_05_02_01.ProofsLocallyConstantFactor: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.2.1 #41 `rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.1 #41, `OSR.Rubi.rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsLocallyConstantFactor` (similarity 1.0).
- Finding: branch cut over C: stated where b + a sin(e + f x) is not 0 or a negative real number and d + c sin(e + f x) is not 0 or a negative real number; the rule claims nothing at the other points, and a proof over ℂ also shows that they contain no open region.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]], LeQ[-2, Add[m, n], 0]}
result:     Star[Multiply[Sqrt[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Sin[Add[e, Multiply[f, x]]], Add[m, n]], -1]], x]]
```
