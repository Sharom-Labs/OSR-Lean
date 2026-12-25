# Chapter04.Section04_07_05.ProofsUnreleasedRules033To065BySubstitution: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsUnreleasedRules033To065BySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.7.5 #71 `rubi04_07_05Rule071FunctionTimesSinPowerRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_05Rule071FunctionTimesSinPowerRewriting_holds_real_integer_exponents`, `rubi04_07_05Rule071FunctionTimesSinPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.7 #67, `OSR.Rubi.rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_07.ProofsRules046To068BySubstitution` (similarity 0.58).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., sin[v_]], m_]], x_symbol]
conditions: {FreeQ[c, x], LinearQ[v, x], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]], Not[SumQ[u]], InverseFunctionFreeQ[u, x]}
result:     With[{Set[w, FunctionOfTrig[Multiply[u, Power[Sin[Multiply[v, Power[2, -1]]], Multiply[2, m]], Power[Power[Multiply[c, Tan[Multiply[v, Power[2, -1]]]], m], -1]], x]]}, Condition[Star[Multiply[Power[Multiply[c, Sin[v]], m], Power[Multiply[c, Tan[Multiply[v, Power[2, -1]]]], m], Power[Power[Sin[Multiply[v, Power[2, -1]]], Multiply[2, m]], -1]], Int[Multiply[u, Power[Sin[Multiply[v, Power[2, -1]]], Multiply[2, m]], Power[Power[Multiply[c, Tan[Multiply[v, Power[2, -1]]]], m], -1]], x]], And[Not[FalseQ[w]], FunctionOfQ[NonfreeFactors[Tan[w], x], Multiply[u, Power[Sin[Multiply[v, Power[2, -1]]], Multiply[2, m]], Power[Power[Multiply[c, Tan[Multiply[v, Power[2, -1]]]], m], -1]], x]]]]
```
