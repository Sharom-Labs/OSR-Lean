module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedRule009
public import OSR.Toolkit.RealNestedAffinePower
public import OSR.Toolkit.RealReciprocalTrigFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # A real power reduction that preserves the source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute-value residual is defined even where the signed residual has no value. -/
def rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase : CalculusRule :=
  realPowerFactorRule rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewriting
    (.pow (.app2 .mul (.var "g") (nestedTrigBase .sec)) (.var "p"))
    (.pow (reciprocalTrigFactor (.app1 .abs (nestedTrigBase .cos))) (.var "p"))
    (some (false, nestedAffineTrigWeight .csc))

theorem rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase_holds_real :
    rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  realPowerFactorRule_holds _ _ _ _ rfl rfl rfl (by decide)
    (scaled_secant_factor_replacement "g" "p" (by decide) (by decide))

/-- An instance near zero where the original integrand is real but the signed reduction is not. -/
theorem rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase_instance :
    let env : String → ℝ := fun s => if s = "e" then 3 * Real.pi/4 else
      if s = "g" then -1 else if s = "p" then 1/2 else if s = "a" then 3 else 1
    (∀ c ∈ rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase.body := by
  let z (v : ℝ) := 3 * Real.pi/4 + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hS : ContinuousAt (Real.sin ∘ z) 0 := Real.continuous_sin.continuousAt.comp hz
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hangle : 3 * Real.pi/4 = Real.pi - Real.pi/4 := by ring
  have hS0 : (Real.sin ∘ z) 0 = Real.sqrt 2 / 2 := by simp [z,hangle,Real.sin_pi_sub,Real.sin_pi_div_four]
  have hC0 : (Real.cos ∘ z) 0 = -(Real.sqrt 2 / 2) := by simp [z,hangle,Real.cos_pi_sub,Real.cos_pi_div_four]
  have hC : ContinuousAt (Real.cos ∘ z) 0 := Real.continuous_cos.continuousAt.comp hz
  refine ⟨by simp [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase,realPowerFactorRule], ?_⟩
  filter_upwards [hS.eventually_const_lt (show 0 < (Real.sin ∘ z) 0 by rwa [hS0]),
    hC.eventually_lt_const (show (Real.cos ∘ z) 0 < 0 by rw [hC0]; exact neg_neg_of_pos hR)] with v hs hc
  have hp : PowerExtension.real.powDefined (-(Real.cos (z v))⁻¹) (1/2) :=
    (real_pow_defined_iff _ _).2 (.inl (neg_pos.mpr (inv_lt_zero.mpr hc)))
  have hw : PowerExtension.real.powDefined (3 + (Real.sin (z v))⁻¹) 1 :=
    (real_pow_defined_iff _ _).2 (.inl (add_pos (by norm_num) (inv_pos.mpr hs)))
  simp only [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAbsoluteBase,realPowerFactorRule,rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewriting,
    DefinedWithPowers,evalWithPowers,Expr.closed,Bool.false_eq_true,false_and,false_or,true_and,and_true,
    Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "g" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"),
    String.reduceEq, ite_true, ite_false, one_mul, neg_one_mul,
    TrigAndExpLaws.real.csc_eq, TrigAndExpLaws.real.sec_eq]
  exact ⟨⟨hc.ne,hp⟩,hs.ne',hw⟩

end OSR.Rubi
