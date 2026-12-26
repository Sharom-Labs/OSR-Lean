# Chapter04.Section04_07_05.ProofsRules069To083AndUnreleasedRule072OfFunctionOfTanBySubstitution: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsRules069To083AndUnreleasedRule072OfFunctionOfTanBySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.7.5 #68 `rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting_holds_complex_integer_exponents`, `rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.5 #68, `OSR.Rubi.rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter04.Section04_07_05.ProofsAbsolutePowerFlattening` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Multiply[a., Power[F_[Add[c., Multiply[d., x_]]], p_]], n_]], x_symbol]
conditions: {FreeQ[{a, c, d, n, p}, x], InertTrigQ[F], Not[IntegerQ[n]], IntegerQ[p]}
result:     With[{Set[v, ActivateTrig[F[Add[c, Multiply[d, x]]]]]}, Star[Multiply[Power[a, IntPart[n]], Power[Multiply[v, Power[NonfreeFactors[v, x], -1]], Multiply[p, IntPart[n]]], Power[Multiply[a, Power[v, p]], FracPart[n]], Power[Power[NonfreeFactors[v, x], Multiply[p, FracPart[n]]], -1]], Int[Multiply[ActivateTrig[u], Power[NonfreeFactors[v, x], Multiply[n, p]]], x]]]
```
