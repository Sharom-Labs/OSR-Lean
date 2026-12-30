module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For a nonintegral order a defined sine power has a positive base. The scaled direct or
reciprocal sine base then forces a positive scale. -/
theorem pos_scale_of_defined_sine_power {b u n : ℝ} (hn : ¬ ∃ k : ℤ, n = ↑k)
    (hu : RealPowerIsDefined u n)
    (hs : RealPowerIsDefined (b * u) n ∨ RealPowerIsDefined (b * u⁻¹) n) : 0 < b := by
  have pos {v : ℝ} (h : RealPowerIsDefined v n) : 0 < v :=
    h.elim id (fun h => False.elim (hn h.2))
  exact hs.elim (fun h => pos_of_mul_pos_left (pos h) (pos hu).le)
    (fun h => pos_of_mul_pos_left (pos h) (inv_pos.2 (pos hu)).le)

/-- With `b=-1`, `c=-π/2`, `d=1`, `n=1/2` and `x=0`, the source is real but the residual takes a square root of a negative sine. -/
theorem rubi04_05_01_01Rule006CscPowerRewriting_negative_scale_counterexample :
    ¬ rubi04_05_01_01Rule006CscPowerRewriting.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  let env : String → ℝ := fun s => if s = "b" then -1 else if s = "c" then -(Real.pi / 2) else if s = "n" then 1/2 else 1
  have hc : ∀ q ∈ rubi04_05_01_01Rule006CscPowerRewriting.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env q := by
    norm_num [rubi04_05_01_01Rule006CscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, env, intValue?_eq_some_iff, Real.rpow_natCast, Real.rpow_neg_one]
  have hv : ∀ᶠ x : ℝ in 𝓝 0, Real.sin (-(Real.pi / 2) + x) < 0 := by
    have H : Continuous (fun x : ℝ => Real.sin (-(Real.pi / 2) + x)) := by fun_prop
    exact H.continuousAt.eventually (Iio_mem_nhds (by norm_num [Real.sin_neg]))
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_05_01_01Rule006CscPowerRewriting.body := by
    filter_upwards [hv] with v hv
    have hi := inv_lt_zero.mpr hv
    simp [rubi04_05_01_01Rule006CscPowerRewriting, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real, env, RealFunctions.csc, hv.ne, hi]
  have hI := ((h env hc 0 hF).1 _ List.mem_cons_self).self_of_nhds
  norm_num [rubi04_05_01_01Rule006CscPowerRewriting, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real, env, Real.sin_neg, RealPowerIsDefined] at hI
  obtain ⟨k, hk⟩ := hI.1
  exact real_half_ne_intCast k (by simpa [one_div] using hk)

end OSR.Rubi
