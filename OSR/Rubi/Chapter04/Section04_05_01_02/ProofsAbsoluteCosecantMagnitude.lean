module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules005To086
public import OSR.Toolkit.RealReciprocalTrigFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # A real power reduction that preserves the source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute-value residual is defined even where the signed residual has no value. -/
def rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase : CalculusRule :=
  realPowerFactorRule rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewriting
    (.pow (affineCosecantSource "e" "f") (.var "m"))
    (.pow (affineCosecantMagnitude "e" "f") (.var "m"))
    (some (false, .pow (.app2 .mul (.var "d") (nestedTrigBase .csc)) (.var "n")))

theorem rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase_holds_real :
    rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  realPowerFactorRule_holds _ _ _ _ rfl rfl rfl (by decide)
    (affine_cosecant_factor_replacement "e" "f" "m" (by decide) (by decide) (by decide))

/-- An instance near zero where the original integrand is real but the signed reduction is not. -/
theorem rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase_instance :
    let env : String → ℝ := fun s => if s = "e" then -Real.pi/4 else
      if s = "a" then -1 else if s = "b" then -1 else if s = "d" then -1 else if s = "m" then 1/2 else 1
    (∀ c ∈ rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase.body := by
  let z (v : ℝ) := -Real.pi/4 + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hS : ContinuousAt (Real.sin ∘ z) 0 := Real.continuous_sin.continuousAt.comp hz
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hS0 : (Real.sin ∘ z) 0 = -(Real.sqrt 2 / 2) := by simp [z,neg_div,Real.sin_neg,Real.sin_pi_div_four]
  have hR1 : Real.sqrt 2 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨by simp [rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase,realPowerFactorRule], ?_⟩
  filter_upwards [hS.eventually_const_lt (show -1 < (Real.sin ∘ z) 0 by rw [hS0]; linarith),
    hS.eventually_lt_const (show (Real.sin ∘ z) 0 < 0 by rw [hS0]; exact neg_neg_of_pos hR)] with v hSlo hShi
  have hL : (1:ℝ) < -(Real.sin (z v))⁻¹ := by
    have hpos : 0 < -Real.sin (z v) := neg_pos.mpr hShi
    have hlt : -Real.sin (z v) < 1 := by change -1 < Real.sin (z v) at hSlo; linarith
    rw [← inv_neg]
    rw [← one_div]
    exact (lt_div_iff₀ hpos).2 (by rwa [one_mul])
  have hp : PowerExtension.real.powDefined (-1 + -(Real.sin (z v))⁻¹) (1/2) :=
    (real_pow_defined_iff _ _).2 (.inl (by linarith))
  have hw : PowerExtension.real.powDefined (-(Real.sin (z v))⁻¹) 1 :=
    (real_pow_defined_iff _ _).2 (.inl (by linarith))
  simp only [rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewritingAbsoluteBase,realPowerFactorRule,rubi04_05_01_02Rule042PowerOfLinearInCscTimesCscPowerRewriting,
    DefinedWithPowers,evalWithPowers,Expr.closed,Bool.false_eq_true,false_and,false_or,true_and,and_true,
    Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"),
    String.reduceEq, ite_true, ite_false, one_mul, neg_one_mul,
    TrigAndExpLaws.real.csc_eq, TrigAndExpLaws.real.sec_eq]
  exact ⟨⟨hShi.ne,hp⟩,hShi.ne,hw⟩

end OSR.Rubi
