module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the release selectors without a sign test on the scale. -/
def negativeCosecantScaleWrittenChart (r : CalculusRule) (id : String) : CalculusRule :=
  { r with id := id, conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

def rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted : CalculusRule :=
  negativeCosecantScaleWrittenChart rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting "integration.rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted"

private noncomputable def scaleSample (s : String) : ℝ :=
  if s = "e" then -(Real.pi / 6) else if s = "d" then -1 else if s = "a" then 3 else if s = "b" then 1 else 1

private theorem sine_near_negative_half : ∀ᶠ v : ℝ in 𝓝 0, -(3/5 : ℝ) < Real.sin (-(Real.pi / 6) + v) ∧ Real.sin (-(Real.pi / 6) + v) < -(2/5 : ℝ) := by
  have H : Continuous (fun v : ℝ => Real.sin (-(Real.pi / 6) + v)) := by fun_prop
  exact H.continuousAt.eventually (Ioo_mem_nhds (by norm_num [Real.sin_neg, Real.sin_pi_div_six]) (by norm_num [Real.sin_neg, Real.sin_pi_div_six]))

/-- At `d=−1` and phase `−π/6` the source is regular but the written residual has a negative root argument. -/
theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted_not_holds_real : ¬ rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  let r := rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl scaleSample (0 : ℝ)
    ?_ ?_ r.integrals[0] (by simp [r, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted, negativeCosecantScaleWrittenChart, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting]) ?_ h
  · intro c hc
    simp only [r, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted, negativeCosecantScaleWrittenChart, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, scaleSample, Real.rpow_natCast, intValue?_eq_some_iff]
  · filter_upwards [sine_near_negative_half] with v hv
    have hn : Real.sin (-(Real.pi / 6) + v) < 0 := by linarith [hv.2]
    have hi := inv_lt_zero.mpr hn
    have hInv : 0 < 3 + (Real.sin (-(Real.pi / 6) + v))⁻¹ := by
      have hl : 3 * Real.sin (-(Real.pi / 6) + v) < -1 := by linarith [hv.2]
      have hr : (3 + (Real.sin (-(Real.pi / 6) + v))⁻¹) * Real.sin (-(Real.pi / 6) + v) < 0 := by
        rw [add_mul, inv_mul_cancel₀ hn.ne]
        linarith
      exact pos_of_mul_neg_left hr hn.le
    norm_num [r, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted, negativeCosecantScaleWrittenChart, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting,
      scaleSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Function.update, RealFunctions.csc, hv.1, hn.ne, hn.le, hn, hi, Real.sqrt_ne_zero', intValue?_eq_some_iff, hInv, hInv.le, hInv.ne', RealPowerIsDefined]
  · norm_num [r, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted, negativeCosecantScaleWrittenChart, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting,
      scaleSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Function.update, Real.sin_neg, Real.sin_pi_div_six, Real.rpow_neg_one, intValue?_eq_some_iff]

abbrev cosecantRootScaleSine : Expr := .app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))

abbrev normalizedCosecantRootResidual : Expr :=
  .pow (.app2 .mul cosecantRootScaleSine (.app2 .root (.app1 .abs (.app2 .add (.var "b")
    (.app2 .mul (.var "a") cosecantRootScaleSine))) (.int 2))) (.int (-1))

abbrev normalizedCosecantRootFactor : Expr :=
  .app2 .mul (.var "d") (.app2 .root (.app1 .abs (.var "d")) (.int 2))

/-- Keep the source unchanged and normalize the residual root by absolute value. -/
def rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted with
    id := "integration.rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAbsoluteValueForm"
    result := .app2 .mul normalizedCosecantRootFactor (.var "I1")
    integrals := [("I1", normalizedCosecantRootResidual)] }

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAbsoluteValueForm_holds_real :
    rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values_near (by decide) fun env _ _ _ => ?_
  refine ⟨env "d" * √|env "d"|, .of_forall fun x hx => ?_⟩
  unfold rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAbsoluteValueForm rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingAsPrinted negativeCosecantScaleWrittenChart rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting at hx ⊢
  dsimp only [AllIntegrandsDefined, cosecantRootScaleSine, normalizedCosecantRootResidual, normalizedCosecantRootFactor]
  slope_values [normalizedCosecantRootResidual] at hx ⊢
  simp only [FieldInterpretation.real, PowerExtension.real, RealFunctions.csc,
    intValue_real_two, Int.reduceNeg, true_and, and_true, forall_const] at hx ⊢

  generalize Real.sin (env "e" + env "f" * x) = u at hx ⊢
  obtain ⟨⟨hu, hp⟩, ⟨_, hA⟩, hroot⟩ := hx
  have hint : ¬ ∃ n : ℤ, (3 : ℝ) * 2⁻¹ = ↑n :=
    fun ⟨n, hn⟩ => (InterpretationLaws.not_exists_int_and_of_not_dvd
      (e := (3 : ℝ) * 2⁻¹) (Q := fun _ => True) 3 2 (by decide) (by norm_num)) ⟨n, hn, trivial⟩
  have hd : 0 < env "d" * (1 / u) := by
    rcases hp with ⟨n, hn, _⟩ | h | ⟨_, n, hn⟩
    · exact (hint ⟨n, hn⟩).elim
    · exact h
    · exact (hint ⟨n, hn⟩).elim
  have hprod : (env "a" + env "b" * (1 / u)) * u = env "b" + env "a" * u := by
    field_simp
    ring
  have hB : √|env "b" + env "a" * u| = √(env "a" + env "b" * (1 / u)) * √|u| := by
    rw [← Real.sqrt_mul hA, ← abs_of_nonneg hA, ← abs_mul, hprod]
  have hD : √(env "d" * (1 / u)) = √|env "d"| / √|u| := by
    rw [← Real.sqrt_div (abs_nonneg _), ← abs_div, abs_of_nonneg (show 0 ≤ env "d" / u by simpa [div_eq_mul_inv] using hd.le)]
    simp only [div_eq_mul_inv, one_mul]
  have hU : √|u| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hu)).ne'
  refine ⟨⟨abs_nonneg _, by rw [hB]; exact mul_ne_zero hu (mul_ne_zero hroot hU)⟩, abs_nonneg _, ?_⟩
  rw [show (3 : ℝ) * 2⁻¹ = 1 / 2 + 1 by norm_num,
    Real.rpow_add hd, Real.rpow_one, ← Real.sqrt_eq_rpow, hD, hB]
  field_simp

end OSR.Rubi
