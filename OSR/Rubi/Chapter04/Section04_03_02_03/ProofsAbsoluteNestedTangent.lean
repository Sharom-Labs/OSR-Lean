module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedRules001To008
public import OSR.Toolkit.RealNestedAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # Flatten the tangent power while retaining the two affine factors. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology


/-- Use the absolute tangent base in the flattened power. -/
def rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewriting
    (nestedTrigBase .tan) "g" "q" "p" (nestedTrigLinearWeight (nestedTrigBase .tan)) (some (nestedAffineTrigWeight .tan))

theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase_holds_real :
    rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl ?_ (by decide)
  intro env t h
  let z (v : ℝ) := env "e" + env "f" * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  have hd := (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h
  simp only [nestedTrigBase,DefinedWithPowers,evalWithPowers, and_true,true_and,
    Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")] at hd
  simp only [← (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
    nestedTrigBase,evalWithPowers,Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")]
  change ContinuousAt (Real.tan ∘ z) t
  exact ContinuousAt.comp (f := z) (x := t) (Real.continuousAt_tan.2 hd) hz

/-- At zero the phase is `-π/4`, so the inner square is positive but the signed flattened power is undefined. -/
theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase_instance :
    let env : String → ℝ := fun s => if s = "e" then -Real.pi/4 else if s = "q" then 2 else
      if s = "p" then -5/3 else if s = "a" then 3 else if s = "c" then 4 else 1
    (∀ c ∈ rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v)
      rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase.body := by
  let z (v : ℝ) := -Real.pi/4 + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hC : Real.cos (z 0) ≠ 0 := by simp only [z,add_zero,neg_div,Real.cos_neg,Real.cos_pi_div_four]; positivity
  have hT : (Real.tan ∘ z) 0 = -1 := by simp [z,neg_div,Real.tan_neg,Real.tan_pi_div_four]
  have ht := ContinuousAt.comp (f := z) (x := (0:ℝ)) (Real.continuousAt_tan.2 hC) hz
  have ht0 : (Real.tan ∘ z) 0 ≠ 0 := by rw [hT]; norm_num
  have ha : 0 < 3 + (Real.tan ∘ z) 0 := by rw [hT]; norm_num
  have hc : 0 < 4 + (Real.tan ∘ z) 0 := by rw [hT]; norm_num
  refine ⟨by simp [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase,
    nestedRealPowerReduction], ?_⟩
  filter_upwards [(Real.continuous_cos.continuousAt.comp hz).eventually_ne hC, ht.eventually_ne ht0,
    (ht.const_add 3).eventually_const_lt ha, (ht.const_add 4).eventually_const_lt hc] with v hCv hTv hav hcv
  have hq : PowerExtension.real.powDefined (Real.tan (z v)) 2 :=
    (real_pow_defined_iff _ _).2 (.inr ⟨hTv,2,by norm_num⟩)
  have hp : PowerExtension.real.powDefined (Real.tan (z v) ^ (2 : ℕ)) (-5/3) :=
    (real_pow_defined_iff _ _).2 (.inl (sq_pos_of_ne_zero hTv))
  simp only [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingAbsoluteBase,
    nestedRealPowerReduction,rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewriting,
    DefinedWithPowers,evalWithPowers,Expr.closed,Bool.false_eq_true,false_and,false_or,true_and,and_true,
    Toolkit.real_pow_eq,Real.rpow_two,Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "g" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    Function.update_of_ne (by decide : "q" ≠ "x"), String.reduceEq, ite_true, ite_false, one_mul]
  exact ⟨⟨⟨⟨hCv,hq⟩,hp⟩,hCv,(real_pow_defined_iff _ _).2 (.inl hav)⟩,
    hCv,(real_pow_defined_iff _ _).2 (.inl hcv)⟩

end OSR.Rubi
