module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.RealReciprocalTrigFactors
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev scaledCsc : Expr := .app2 .mul (.var "d") (nestedTrigBase .csc)
abbrev inverseMagnitudeSine : Expr := reciprocalTrigFactor (.app1 .abs (nestedTrigBase .sin))
abbrev cscMagnitudeResidual : Expr := .app2 .mul (.pow inverseMagnitudeSine (.var "n"))
  (.pow (affineCosecantMagnitude "e" "f") (.var "m"))

private theorem scaled_cosecant_factor_replacement :
    RealPowerFactorReplacement (.pow scaledCsc (.var "n")) (.pow inverseMagnitudeSine (.var "n")) := by
  refine real_power_factor_replacement _ _ "n" (by decide) ?_
  intro env t
  dsimp only
  intro ht hp
  let z (v : ℝ) := env "e" + env "f" * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  simp (config := {decide := true}) only [scaledCsc, inverseMagnitudeSine, nestedTrigBase, reciprocalTrigFactor,
    evalWithPowers, Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
    TrigAndExpLaws.real.csc_eq, real_interpretation_abs_eq, real_abs_defined, DefinedWithPowers, true_and, and_true] at ht hp ⊢
  change ContinuousAt (fun v => env "d" * ((Real.sin ∘ z) v)⁻¹) t ∧ _
  refine ⟨((Real.continuous_sin.continuousAt.comp hz).inv₀ ht).const_mul _, |env "d"|, ?_, ?_⟩
  · exact abs_pos.2 (fun h => (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hp)) (by rw [h, zero_mul]))
  · refine .of_forall fun v hv => ⟨abs_ne_zero.mpr hv, ?_⟩
    rw [abs_mul, abs_inv, Int.cast_one, one_div]

/-- Remove both cosecants from the residual while keeping the signs of the original powers in the quotient. -/
def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude : CalculusRule :=
  { rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting with
    id := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.id ++ "ByMagnitude"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:84"
    conditions := []
    result := .app2 .mul (.app2 .div rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.body cscMagnitudeResidual) (.var "I1")
    integrals := [("I1", cscMagnitudeResidual)] }

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude_holds_real : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  simp only [CalculusRule.HoldsOffAllCuts, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, by decide⟩ ?_
  intro env _ t ht
  have eq := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  simp only [← (eq _ _).2] at ht
  obtain ⟨K, hK⟩ := scaled_cosecant_factor_replacement env t ht.1
  obtain ⟨J, hJ⟩ := affine_cosecant_factor_replacement "e" "f" "m" (by decide) (by decide) (by decide) env t ht.2
  refine ⟨K*J, ?_⟩
  filter_upwards [hK, hJ] with v hk hj hsrc
  simp only [AllIntegrandsDefined, ← (eq _ _).1, ← (eq _ _).2] at hsrc ⊢
  obtain ⟨dk, pk, vk⟩ := hk hsrc.1
  obtain ⟨dj, pj, vj⟩ := hj hsrc.2
  refine ⟨⟨⟨dk,dj⟩, trivial⟩, ?_, ?_, ?_⟩
  · exact ⟨hsrc, ⟨dk,dj⟩, (mul_pos pk pj).ne'⟩
  · apply (div_eq_iff (mul_pos pk pj).ne').2
    change _ * _ = _
    simp only [scaledCsc, nestedTrigBase, affineCosecantSource, reciprocalTrigPhase] at vk vj
    rw [vk, vj]
    ring
  · change _ * (_ * _) = _ * _
    simp only [scaledCsc, nestedTrigBase, affineCosecantSource, reciprocalTrigPhase] at vk vj
    rw [vk, vj]
    ring

/-- The two positive residual bases are defined on every original real source neighborhood. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting_covered_by_variants_real :
    rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.CoveredByVariants [] [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E : HeadInterpretation ℝ := .none
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "a" ∨ s = "d" ∨ s = "n" then 1 else 0
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_⟩
    norm_num [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, CoverageReading.SourceAt, CoverageReading.real,
      ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      RealFunctions.csc, Real.rpow_two, intValue?_eq_some_iff, env]
  · intro E _ env t ht
    exact ⟨rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude, List.mem_singleton_self _, by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingByMagnitude], ht.2⟩

end OSR.Rubi
