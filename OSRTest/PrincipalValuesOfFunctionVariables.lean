import Mathlib.Tactic
import OSR.FractionalPower.PrincipalValues.RulesWithScaledFunctions
import OSR.Rubi.Chapter05.Section05_01_04.ProofsRootWeightedAngleByPartsOffCut
import OSR.Toolkit.BranchCuts

/-!
Function variables with factors, integers that follow from a condition, inverse functions in a base, and two rules whose cut is not thin with principal values.
-/

namespace OSRTest.PrincipalValuesOfFunctionVariables

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi Filter Topology

private def u : Expr := .fn "u" (.args [.var "x"])

/-! ## Factors -/

example : u.withFactors [("u", "c")] = .app2 .mul (.var "c") u := by decide
example : u.withFactors [("v", "c")] = u := by decide

/-- The new parameter must occur nowhere. -/
example : (Expr.app2 .mul (.var "c") u).isFreeOf ["c"] = false := by decide

/-! ## Inverse functions -/

/-- `arccosh (1 + x)` is analytic where it has a value.  `ln x` has values on its cut too, so it is not. -/
example : (Expr.app1 .arccosh (.app2 .add (.int 1) (.var "x"))).isAnalyticIn "x" = true := by decide
example : (Expr.app1 .ln (.var "x")).isAnalyticIn "x" = false := by decide

/-- An argument without `x` may lie anywhere, also on the cut. -/
example : (Expr.app1 .ln (.var "a")).isAnalyticIn "x" = true := by decide

/-! ## Integers -/

/-- `n` is an integer if `(n - 1) / 2` is one. -/
example : (Expr.var "n").isIntegerIf (integersIn [.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1))))]) = true := by
  decide

/-- It is not if `2 n` is one. -/
example : (Expr.var "n").isIntegerIf (integersIn [.int (.app2 .mul (.int 2) (.var "n"))]) = false := by decide

/-! ## Two rules that need another condition -/

/-- `c = e = 0`, `d = -1`, `m = p = 1`: the radicand `d + e x²` is `-1` everywhere. -/
def sampleOnCut : String → ℂ := fun s => if s = "d" then -1 else if s = "m" ∨ s = "p" then 1 else 0

theorem not_powDefined_neg_one_half (E : HeadInterpretation ℂ) : ¬ (PowerExtension.complexWithHeads E).powDefined (-1) (1 / 2) := by
  rintro (h | ⟨-, k, hk⟩)
  · exact absurd h (by simp [Complex.mem_slitPlane_iff])
  · exact one_half_ne_int k hk

local macro "refute_cut" r:ident s:ident : tactic => `(tactic| (
  intro hr
  have h0 : ((0 : ℂ) ^ (2 : ℂ)) = 0 := by simp
  have hp : ∀ E : HeadInterpretation ℂ, ∀ u v, (PowerExtension.complexWithHeads E).pow u v = u ^ v := fun _ _ _ => rfl
  have h1 : ∀ E : HeadInterpretation ℂ, ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads E).powDefined u 1 := fun E u hu => .inr ⟨hu, 1, by simp⟩
  have hroot : ComplexFunctions.sqrt (-1) ≠ 0 := by unfold ComplexFunctions.sqrt; simp
  have two : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ht := (hr.2 FieldInterpretation.complex.ext (by simp [HeadInterpretation.Admits, $(Lean.mkIdent (r.getId ++ `heads)):ident])).1
    (by simp [$r:ident]) sampleOnCut (by
      simp [$r:ident, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sampleOnCut, Expr.variesWith, Expr.varList, Expr.closed,
        PrincipalDomain.complex, hp, two]
      exact hroot) 1 (by
      filter_upwards [eventually_ne_nhds one_ne_zero] with v hv
      simp [$r:ident, $s:ident, HasValueOffCuts, evalWithPowers, sampleOnCut, hv, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, h1, hp]
      exact show (1 - 0 ^ 2 : ℂ) ∈ Complex.slitPlane by simp)
  obtain ⟨s, hs⟩ := ht.exists
  have h2 := hs.self_of_nhds.2.2.2.2
  have hv : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation FieldInterpretation.complex.ext)
      (PowerExtension.complexWithHeads FieldInterpretation.complex.ext) (Function.update sampleOnCut "x" s) inverseAngleQuadraticRadicand = -1 := by
    simp [inverseAngleQuadraticRadicand, evalWithPowers, sampleOnCut]
  rcases h2 with ⟨-, n, hn, -⟩ | h2
  · exact one_half_ne_int n (by simpa [evalWithPowers, -one_div] using (intValue?_eq_some_iff _ _).1 hn)
  · refine not_powDefined_neg_one_half FieldInterpretation.complex.ext ?_
    change (PowerExtension.complexWithHeads FieldInterpretation.complex.ext).powDefined
      (evalWithPowers _ _ (Function.update sampleOnCut "x" s) inverseAngleQuadraticRadicand) (((1 : ℤ) : ℂ) / ((2 : ℤ) : ℂ)) at h2
    rw [hv] at h2
    simpa only [Int.cast_one, Int.cast_ofNat] using h2))

theorem rule057_not_holds_with_principal_values :
    ¬ rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.heads .complex := by
  refute_cut rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts

theorem rule058_not_holds_with_principal_values :
    ¬ rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.HoldsWithPrincipalValuesWithHeads rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.heads .complex := by
  refute_cut rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts

end OSRTest.PrincipalValuesOfFunctionVariables
