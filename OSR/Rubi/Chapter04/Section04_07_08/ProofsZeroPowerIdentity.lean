module

public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Toolkit.ZeroPowerIdentity

@[expose] public section

/-! # The closed form at exponent zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroLogTrigPowerSample : String → ℝ
  | "a" => Real.pi / 4
  | "c" => 2
  | "p" => 0
  | _ => 1

private theorem zero_log_trig_sample_near :
    ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x ∧ Real.sin (Real.pi / 4 + Real.log (2*x)) ≠ 0 ∧
      Real.cos (Real.pi / 4 + Real.log (2*x)) ≠ 0 := by
  let z := fun x : ℝ => Real.pi / 4 + Real.log (2*x)
  have h0 : (2 : ℝ) * (1 / 2) ≠ 0 := by norm_num
  have hz : ContinuousAt z (1 / 2) := (continuousAt_id.const_mul 2 |>.log h0).const_add _
  have hz0 : z (1 / 2) = Real.pi / 4 := by norm_num [z]
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have hs : Real.sin (z (1 / 2)) ≠ 0 := by rw [hz0, Real.sin_pi_div_four]; exact hp.ne'
  have hc : Real.cos (z (1 / 2)) ≠ 0 := by rw [hz0, Real.cos_pi_div_four]; exact hp.ne'
  exact (show ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x from Ioi_mem_nhds (by norm_num)).and
    ((Real.continuous_sin.continuousAt.comp hz).eventually_ne hs |>.and
      ((Real.continuous_cos.continuousAt.comp hz).eventually_ne hc))

/-- At `p = 0` the integrand is one wherever the original power is defined. -/
def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower : CalculusRule :=
  { rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.heads : List HeadSemantics := []

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower_holds_real :
    rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower_holds_complex :
    rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower_instance :
    ZeroPowerRealPoint rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution zeroLogTrigPowerSample (1 / 2) := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution, zeroLogTrigPowerSample])
  filter_upwards [zero_log_trig_sample_near] with x ⟨hx, hs, hc⟩
  zero_power_real_values [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionZeroPower, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution, zeroLogTrigPowerSample]
  exact ⟨⟨⟨Or.inl hx, hx⟩, hc⟩, Or.inr ⟨by simpa only [RealFunctions.sec, one_div] using inv_ne_zero hc, 0, by norm_num⟩⟩

/-- At `p = 0` the integrand is one wherever the original power is defined. -/
def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower : CalculusRule :=
  { rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.heads : List HeadSemantics := []

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower_holds_real :
    rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower_holds_complex :
    rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower_instance :
    ZeroPowerRealPoint rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution zeroLogTrigPowerSample (1 / 2) := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution, zeroLogTrigPowerSample])
  filter_upwards [zero_log_trig_sample_near] with x ⟨hx, hs, hc⟩
  zero_power_real_values [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionZeroPower, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution, zeroLogTrigPowerSample]
  exact ⟨⟨⟨Or.inl hx, hx⟩, hs⟩, Or.inr ⟨by simpa only [RealFunctions.csc, one_div] using inv_ne_zero hs, 0, by norm_num⟩⟩

end OSR.Rubi
