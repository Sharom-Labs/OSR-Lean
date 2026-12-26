module

public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Toolkit.ZeroPowerIdentity
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # Integrands with a factor at order zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroFactorSample04010001 : String → ℝ
  | "m" => 0
  | "e" => Real.pi / 4
  | _ => 1

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor : CalculusRule :=
  { rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution with
    id := "integration.rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor_holds_real :
    rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution (InterpretationLaws.realWithHeads E)

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor_holds_complex :
    rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution (InterpretationLaws.complexWithHeads E)

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor_instance :
  ZeroPowerRealPoint rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution zeroFactorSample04010001 0 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor, rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution, zeroFactorSample04010001]
  · have h0 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    have hsin : ContinuousAt (fun x : ℝ => Real.sin (Real.pi / 4 + x)) 0 :=
      Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
    have hcos : ContinuousAt (fun x : ℝ => Real.cos (Real.pi / 4 + x)) 0 :=
      Real.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)
    have hs := continuousAt_const.eventually_lt hsin (show (0 : ℝ) < Real.sin (Real.pi / 4 + 0) by
      simpa only [add_zero, Real.sin_pi_div_four] using h0)
    have hc := continuousAt_const.eventually_lt hcos (show (0 : ℝ) < Real.cos (Real.pi / 4 + 0) by
      simpa only [add_zero, Real.cos_pi_div_four] using h0)
    filter_upwards [hs, hc] with x hx hy
    zero_power_real_values [rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor, rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution, zeroFactorSample04010001]
    exact ⟨Or.inl hx, Or.inl hy⟩
  · zero_power_real_values [rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitutionZeroPowerFactor, rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution, zeroFactorSample04010001]

end OSR.Rubi
