module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Affine substitution with a positive real slope -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope : CalculusRule := { rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:111"
  conditions := [.gt (.var "v1") (.int 0)] }

/-- The positive slope rescales a defined real power without changing its branch. -/
private theorem positive_slope_power {env : String → ℝ} {v : ℝ} (hb : 0 < env "v1") :
    EqualValuesUpToFactor .real .real ((env "v1" ^ (env "m" + 1))⁻¹ * env "v1")
      (Function.update env "x" v) (Function.update env "x" (env "v0" + env "v1" * v))
      (.pow (.var "x") (.var "m"))
      (.pow (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "v0"))) (.var "m")) := by
  intro h
  have hv : PowerExtension.real.powDefined v (env "m") := by
    simpa [DefinedWithPowers, evalWithPowers] using h
  have hd : PowerExtension.real.powDefined (env "v1" * v) (env "m") := by
    rcases hv with hv | ⟨hv, k, hk⟩
    · exact .inl (mul_pos hb hv)
    · exact .inr ⟨mul_ne_zero hb.ne' hv, k, hk⟩
  have hval : PowerExtension.real.pow (env "v1" * v) (env "m") =
      env "v1" ^ env "m" * PowerExtension.real.pow v (env "m") := by
    rcases hv with hv | ⟨hv, k, hk⟩
    · exact Real.mul_rpow hb.le hv.le
    · rw [hk, PowerDerivativeLaws.real.pow_int, PowerDerivativeLaws.real.pow_int, mul_zpow, Real.rpow_intCast]
  have he : env "v0" + env "v1" * v + -1 * env "v0" = env "v1" * v := by ring
  simp only [DefinedWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "v0" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Int.cast_neg, Int.cast_one, he, true_and]
  refine ⟨.inr hd, ?_⟩
  rw [hval, Real.rpow_add hb, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hb (env "m")).ne', hb.ne']

private theorem rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope_substitution : SubstitutionHoldsForAllExponents .real .real rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.x rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.conditions rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.body rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.result
      rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.integrals rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.substs := by
  let K := PowerDerivativeLaws.real
  have hpos (env : String → ℝ)
      (hc : ∀ c ∈ rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.conditions, ConditionHoldsWithPowers .real .real env c) : 0 < env "v1" := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] using
      hc _ (List.mem_singleton_self _)
  simp only [rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope, rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution]
  refine substitutionHoldsForAllExponents_affine_const "v0" "v1" ?_ (fun env hc => (hpos env hc).ne') ?_
  · intro env Φ v hb hc
    have hd : PowerExtension.real.powDefined (env "v1") (env "m" + 1) := .inl (hpos env hc)
    have h0 : PowerExtension.real.pow (env "v1") (env "m" + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (hpos env hc) _).ne'
    simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hd, h0]
  · intro env hc hb v
    simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one, one_mul]
    exact EqualValuesUpToFactor.mul_right (positive_slope_power (v := v) (hpos env hc))
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide))))
        (.var rfl) (by decide))

theorem rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope_holds_real : rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope_substitution

end OSR.Rubi
