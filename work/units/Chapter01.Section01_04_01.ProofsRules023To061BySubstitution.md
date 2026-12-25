# Chapter01.Section01_04_01.ProofsRules023To061BySubstitution: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsRules023To061BySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.4.1 #40 `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_holds_real_integer_exponents`, `rubi01_04_01Rule040FunctionTimesTwoFunctionPowersRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.1 #39, `OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsRules006To078WithFunctionsInPlaceOfConstants` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., v_], m_], Power[Multiply[b., v_], n_], Fx.], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], Not[IntegerQ[m]], Not[IntegerQ[n]], Not[IntegerQ[Add[m, n]]]}
result:     Star[Multiply[Power[b, IntPart[n]], Power[Multiply[b, v], FracPart[n]], Power[Multiply[Power[a, IntPart[n]], Power[Multiply[a, v], FracPart[n]]], -1]], Int[Multiply[Power[Multiply[a, v], Add[m, n]], Fx], x]]
```
