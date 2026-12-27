import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByExpansion
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByReduction

/-!
Rotated parameters: what the check accepts and refuses, what it reads from the conditions, and six rules that are true
in the old statement but not with principal values.
-/

namespace OSRTest.PrincipalValuesFromRotatedParameters

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi Filter Topology

private def a : Expr := .var "a"
private def b : Expr := .var "b"
private def x : Expr := .var "x"

/-- `∫ √a dx = √a x`, with the conditions `cs`. -/
private def rule (cs : List Condition) (body result : Expr) : CalculusRule where
  id := "test.rotatedParameters"
  priority := 0
  description := ""
  provenance := provenanceFromCalculusRulesAndRubi "principal-values-test"
  shape := .antideriv
  x := "x"
  independent := ["a", "b", "p"]
  conditions := cs
  body := body
  result := result

private def root (e : Expr) : Expr := .app2 .root e (.int 2)

/-! ## The check -/

example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [("a", [([], 2)])] = true := by decide

/-- A base that doesn't move can be on its cut. -/
example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [] = false := by decide

/-- A base must not move over the cut from above. -/
example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [("a", [([], -2)])] = false := by decide

/-- The terms of a sum must move together. -/
example : (rule [] (root (.app2 .add a b)) (.app2 .mul (root (.app2 .add a b)) x)).canUseRotatedParameters [] [("a", [([], 2)])] = false := by
  decide

/-- `√(a x)` in the result needs the integrand to keep `a x` off the cut. -/
example : (rule [] a (.app2 .mul a (.app2 .mul (root x) (root x)))).canUseRotatedParameters [] [("a", [([], 2)]), ("x", [([], 2)])] = false := by
  decide

/-! ## Bases of exponentials -/

/-- `∫ F ^ (a x) dx = F ^ (a x)/(a ln F)`, with `F ^ exp(-δ)` and `exp(δ) a`. -/
private def exponential (base result : Expr) : CalculusRule :=
  { rule [.ne (.var "F") (.int 1)] (.pow base (.app2 .mul a x))
      (.app2 .div (.pow base (.app2 .mul a x)) (.app2 .mul a result)) with independent := ["a", "F"] }

private def numberF : Expr := .var "F"

example : (exponential numberF (.app1 .ln numberF)).canUseRotatedParameters [] [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)])] = true := by decide

/-- The coefficient has to change with the base. -/
example : (exponential numberF (.app1 .ln numberF)).canUseRotatedParameters [] [("F", [(["#e"], 1)])] = false := by decide

/-- The exponential grows with the inverse factor. -/
example : (exponential numberF (.app1 .ln numberF)).canUseRotatedParameters [] [("F", [(["#e"], -1)]), ("a", [(["#i"], -1)])] = false := by decide

/-- `F` outside of a logarithm and the base of an exponential has no weight. -/
example : (exponential numberF numberF).canUseRotatedParameters [] [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)])] = false := by decide

/-! ## What the conditions say -/

private def ratio (e f : Expr) : Expr := .app2 .div e f

/-- `0 > -a/b` makes `b/a` positive. -/
example : (ratio b a).isPositiveIn [.gt (.int 0) (.app1 .neg (ratio a b))] = true := by decide

example : (ratio b a).isPositiveIn [.gt (.int 0) (ratio a b)] = false := by decide

/-- `a b² > 0` says nothing about `a`, because `b` can be `i`. -/
example : a.isPositiveIn [.gt (.app2 .mul a (.pow b (.int 2))) (.int 0)] = false := by decide

/-- `a b/b` is 0 for `b = 0`. -/
example : (ratio (.app2 .mul a b) b).isPositiveIn [.gt a (.int 0)] = false := by decide

/-! ## Six rules that need another condition

Rules 114 to 116 and 122 to 124 of section 1.1.2.8 have the condition `n ∉ ℤ` or `d = 0`, and that a half-integer power of `c` is
defined.  In the old statement the second one keeps `c` off the cut.  With principal values it says nothing for `c = -1`, `d = 0`, and the
integrand of the residual integral has `√(c + d x)`, which has no value there. -/

/-- `a = e = 1`, `c = -1`, and 0 for the other parameters. -/
private def sample : String → ℂ := fun s => if s = "a" ∨ s = "e" then 1 else if s = "c" then -1 else 0

private theorem root_not_defined : ¬ FieldInterpretation.complex.rootDefined (-1 + 0 * 1) 2 := by
  rintro ⟨-, h | h⟩
  · norm_num [Complex.mem_slitPlane_iff] at h
  · norm_num at h

/-- Refute the rule `r`, which is `s` with other conditions, at the point 1 for the parameters `sample`; `h` proves that the root is defined
from the value of the first residual integrand. -/
local macro "refute" r:ident s:ident h:term : tactic => `(tactic| (
  intro hr
  have h1 := (hr.2 FieldInterpretation.complex.ext (by simp [HeadInterpretation.Admits, $(Lean.mkIdent (r.getId ++ `heads)):ident])).2.2
  have two : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have one : FieldInterpretation.complex.root 1 2 ≠ 0 := by change (1 : ℂ) ^ (2⁻¹ : ℂ) ≠ 0; simp
  have hdef : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads FieldInterpretation.complex.ext).powDefined u 0 :=
    fun u hu => .inr ⟨hu, 0, by simp⟩
  have h2 := h1 sample (by
    simp [$r:ident, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sample, Expr.variesWith, Expr.varList, Expr.closed,
      PrincipalDomain.complex]) 1 (by
    filter_upwards [eventually_ne_nhds one_ne_zero] with v hv
    simp [$r:ident, $s:ident, undefinedAtZerosOf, undefinedOnBranchCutsOf, HasValueOffCuts, evalWithPowers, sample, hv, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, hdef, PrincipalDomain.complex]
    first | done | exact ⟨⟨two, .inl Complex.one_mem_slitPlane⟩, .inl one⟩ | exact ⟨two, .inl Complex.one_mem_slitPlane⟩)
  have h3 := (h2.1 _ (List.mem_cons_self ..)).self_of_nhds
  exact root_not_defined ($h h3)))

theorem rule114_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion (fun h => h.2.1.1.2.2.2)

theorem rule115_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion (fun h => h.2.1.1.2.2.2)

theorem rule116_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction (fun h => h.1.2.1.1.2.2)

theorem rule122_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion (fun h => h.2.1.1.2.2.2)

theorem rule123_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion (fun h => h.2.1.1.2.2.2)

theorem rule124_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsWithPrincipalValuesWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .complex := by
  refute rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction (fun h => h.1.2.1.1.2.2)

end OSRTest.PrincipalValuesFromRotatedParameters
