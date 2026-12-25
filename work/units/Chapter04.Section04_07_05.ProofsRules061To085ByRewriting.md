# Chapter04.Section04_07_05.ProofsRules061To085ByRewriting: 4.7.5 Inert trig functions

File: `OSR/Rubi/Chapter04/Section04_07_05/ProofsRules061To085ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.7.5 #80 `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting_holds_real_integer_exponents`, `rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.5 #80, `OSR.Rubi.rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_07_05.ProofsOffCutFactors` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Power[v_, m_], p_]], x_symbol]
conditions: {FreeQ[{m, p}, x], Not[IntegerQ[p]], Not[InertTrigFreeQ[v]]}
result:     With[{Set[uu, ActivateTrig[u]], Set[vv, ActivateTrig[v]]}, Star[Multiply[Power[Power[vv, m], FracPart[p]], Power[Power[vv, Multiply[m, FracPart[p]]], -1]], Int[Multiply[uu, Power[vv, Multiply[m, p]]], x]]]
```

### 4.7.5 #81 `rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting_holds_complex_integer_exponents`, `rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.5 #81, `OSR.Rubi.rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_07_05.ProofsRules061To085ByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u., Power[Multiply[Power[v_, m.], Power[w_, n.]], p_]], x_symbol]
conditions: {FreeQ[{m, n, p}, x], Not[IntegerQ[p]], Or[Not[InertTrigFreeQ[v]], Not[InertTrigFreeQ[w]]]}
result:     With[{Set[uu, ActivateTrig[u]], Set[vv, ActivateTrig[v]], Set[ww, ActivateTrig[w]]}, Star[Multiply[Power[Multiply[Power[vv, m], Power[ww, n]], FracPart[p]], Power[Multiply[Power[vv, Multiply[m, FracPart[p]]], Power[ww, Multiply[n, FracPart[p]]]], -1]], Int[Multiply[uu, Power[vv, Multiply[m, p]], Power[ww, Multiply[n, p]]], x]]]
```
