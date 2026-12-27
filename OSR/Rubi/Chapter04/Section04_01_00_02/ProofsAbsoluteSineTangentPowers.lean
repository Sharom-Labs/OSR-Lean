module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.RealSineTangentFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # Combine the sine and tangent powers on the whole source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- A witness on the quadrant where cosine is negative and tangent is positive. -/
def AbsoluteSineTangentExample (r : CalculusRule) : Prop :=
  let env : String → ℝ := fun s => if s = "e" then -(Real.pi - Real.pi/4) else
    if s = "a" then -1 else if s = "m" then 2 else if s = "n" then 1/2 else 1
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) r.body

private theorem absoluteSineTangentExample (r : CalculusRule) (hc : r.conditions = [])
    (hb : r.body = sineTangentFactor) : AbsoluteSineTangentExample r := by
  let z (v : ℝ) := -(Real.pi - Real.pi/4) + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hs : Real.sin (z 0) < 0 := by
    simp only [z,add_zero, Real.sin_neg,Real.sin_pi_sub,Real.sin_pi_div_four]
    exact neg_neg_of_pos hR
  have hc0 : Real.cos (z 0) < 0 := by
    simp only [z,add_zero, Real.cos_neg,Real.cos_pi_sub,Real.cos_pi_div_four]
    exact neg_neg_of_pos hR
  refine ⟨by simp [hc], ?_⟩
  filter_upwards [(Real.continuous_sin.continuousAt.comp hz).eventually_lt_const hs,
    (Real.continuous_cos.continuousAt.comp hz).eventually_lt_const hc0] with v hvS hvC
  have hT : 0 < Real.tan (z v) := by rw [Real.tan_eq_sin_div_cos]; exact div_pos_of_neg_of_neg hvS hvC
  have hm : PowerExtension.real.powDefined (-Real.sin (z v)) 2 :=
    (real_pow_defined_iff _ _).2 (.inl (neg_pos.mpr hvS))
  have hn : PowerExtension.real.powDefined (Real.tan (z v)) (1/2) :=
    (real_pow_defined_iff _ _).2 (.inl hT)
  simp only [hb,sineTangentFactor,nestedTrigBase,DefinedWithPowers,evalWithPowers,Expr.closed,
    Bool.false_eq_true,false_and,false_or,true_and,and_true,Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    String.reduceEq,ite_true,ite_false,one_mul,neg_one_mul]
  exact ⟨hm,hvC.ne,hn⟩

/-- The residual uses absolute sine and cosine without requiring their signs. -/
def rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAbsoluteBase : CalculusRule :=
  realPowerFactorRule rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting sineTangentFactor sineTangentMagnitude none

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAbsoluteBase_holds_real :
    rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  realPowerFactorRule_holds _ _ _ _ rfl rfl rfl (by decide) sine_tangent_factor_replacement

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAbsoluteBase_instance :
    AbsoluteSineTangentExample rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAbsoluteBase :=
  absoluteSineTangentExample _ rfl rfl

/-- The residual uses absolute sine and cosine without requiring their signs. -/
def rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAbsoluteBase : CalculusRule :=
  realPowerFactorRule rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting sineTangentFactor sineTangentMagnitude none

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAbsoluteBase_holds_real :
    rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  realPowerFactorRule_holds _ _ _ _ rfl rfl rfl (by decide) sine_tangent_factor_replacement

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAbsoluteBase_instance :
    AbsoluteSineTangentExample rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAbsoluteBase :=
  absoluteSineTangentExample _ rfl rfl

end OSR.Rubi
