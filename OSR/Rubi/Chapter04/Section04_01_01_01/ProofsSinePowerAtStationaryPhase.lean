module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Scaling the sine power at a stationary phase

Neither sine power varies with the coordinate. The literal multiplier is
therefore constant regardless of the principal arguments of the scaled and
unscaled bases, provided the two written powers have values. The source
already tests the scaled power; only the unscaled divisor must be tested.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The literal sine power ratio at a stationary phase with a defined divisor. -/
def rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase : CalculusRule :=
  { rubi04_01_01_01Rule010SinPowerRewriting with
    id := "integration.rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
    conditions := [.eq (.var "d") (.int 0), .ne (.app1 .sin (.var "c")) (.int 0),
      .or (.int (.var "n")) (.ne (.app2 .add (.app1 .abs (.app1 .sin (.var "c"))) (.app1 .sin (.var "c"))) (.int 0))] }

/-- The positive real norm cancels `z` exactly on the excluded ray. -/
private theorem slitPlane_iff_norm_add_ne_zero (z : ℂ) :
    z ∈ Complex.slitPlane ↔ (‖z‖ : ℂ) + z ≠ 0 := by
  rw [Complex.mem_slitPlane_iff]
  constructor
  · rintro (hr | hi) h
    · have hh := congrArg Complex.re h
      simp at hh
      linarith [norm_nonneg z]
    · exact hi (by simpa using congrArg Complex.im h)
  · contrapose!
    rintro ⟨hr, hi⟩
    have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hr]
    simp

/-- The two constant checks are equivalent to definedness of the unscaled
power on the literal complex chart, not merely sufficient. The power in the
residual still mentions the coordinate, even though this rule fixes the slope
to zero. Hence a nonintegral power on the cut is not part of that chart. -/
theorem Section04_01_01_01.stationary_sine_divisor_iff (c n : ℂ) :
    PowerExtension.complex.powDefined (Complex.sin c) n ↔
      Complex.sin c ≠ 0 ∧
        ((∃ k : ℤ, n = k) ∨ (‖Complex.sin c‖ : ℂ) + Complex.sin c ≠ 0) := by
  rw [← slitPlane_iff_norm_add_ne_zero]
  change (_ ∨ _ ∧ _) ↔ _
  constructor
  · rintro (h | ⟨h, hn⟩)
    · exact ⟨Complex.slitPlane_ne_zero h, .inr h⟩
    · exact ⟨h, .inl hn⟩
  · rintro ⟨h, hn | hs⟩
    · exact .inr ⟨h, hn⟩
    · exact .inl hs

private theorem stationary_sine_power_holds :
    rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase.HoldsOffAllCuts .complex := by
  let L := InterpretationLaws.complex
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hd := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hz := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hU := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hd hz hU
  have hpow := (Section04_01_01_01.stationary_sine_divisor_iff (env "c") (env "n")).2
    ⟨hz, hU.imp (fun ⟨k, hk⟩ => ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩) id⟩
  simp only [rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase, rubi04_01_01_01Rule010SinPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed, hd, FieldInterpretation.complex] at hF ⊢
  have hne := L.alg.ne_zero _ _ hpow
  refine ⟨⟨hF, hpow, hne⟩, hpow, by field_simp, ?_⟩
  exact hasDerivAt_const x _

/-- The complex result holds without a positive-scale or integral-order test. -/
theorem rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase_holds_complex : rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) stationary_sine_power_holds

set_option linter.unusedSimpArgs false in
/-- A nonreal scale and a fractional order work at a stationary phase. -/
theorem rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase_instance_complex :
    let env : String → ℂ := fun s => if s = "b" then 1 + Complex.I else
      if s = "c" then (Real.pi : ℂ) / 6 else if s = "n" then 1 / 2 else 0
    let r := rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  have hs : Complex.sin ((↑Real.pi : ℂ) / 6) = 1 / 2 := by
    rw [show (↑Real.pi : ℂ) / 6 = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_sin, Real.sin_pi_div_six]
    norm_num
  norm_num [rubi04_01_01_01Rule010SinPowerRewritingAtStationaryPhase, rubi04_01_01_01Rule010SinPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, hs, Complex.mem_slitPlane_iff, Complex.mul_re, ← Complex.ofReal_div]
  right
  norm_num [Complex.ext_iff]

end OSR.Rubi
