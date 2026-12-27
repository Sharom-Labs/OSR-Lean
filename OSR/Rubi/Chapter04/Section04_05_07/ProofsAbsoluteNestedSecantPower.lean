module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules001To032
public import OSR.Toolkit.RealNestedAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # Flatten the single nested secant power on its real domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- The absolute base allows a fractional flattened exponent even when `c sec(e+f x)` is negative. -/
def rubi04_05_07Rule004SecPowerRewritingAbsoluteBase : CalculusRule :=
  bareNestedRealPowerReduction rubi04_05_07Rule004SecPowerRewriting
    (.app2 .mul (.var "c") (nestedTrigBase .sec)) "b" "n" "p"

theorem rubi04_05_07Rule004SecPowerRewritingAbsoluteBase_holds_real :
    rubi04_05_07Rule004SecPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  bareNestedRealPowerReduction_holds _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .sec "c" (by decide)) (by decide)

/-- Witness with `c = -1`, `n = 2`, `p = -5/3` and phase `x`. -/
theorem rubi04_05_07Rule004SecPowerRewritingAbsoluteBase_instance :
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "c" then -1 else
      if s = "n" then 2 else if s = "p" then -5/3 else 1
    (∀ c ∈ rubi04_05_07Rule004SecPowerRewritingAbsoluteBase.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v)
      rubi04_05_07Rule004SecPowerRewritingAbsoluteBase.body := by
  refine ⟨by simp [rubi04_05_07Rule004SecPowerRewritingAbsoluteBase,bareNestedRealPowerReduction], ?_⟩
  have hc : Real.cos (0 : ℝ) ≠ 0 := by simp
  filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hc] with v hv
  have hp : PowerExtension.real.powDefined (-(Real.cos v)⁻¹) 2 :=
    (real_pow_defined_iff _ _).2 (.inr ⟨neg_ne_zero.mpr (inv_ne_zero hv),2,by norm_num⟩)
  have hq : PowerExtension.real.powDefined ((Real.cos v)⁻¹ ^ (2 : ℕ)) (-5/3) :=
    (real_pow_defined_iff _ _).2 (.inl (sq_pos_of_ne_zero (inv_ne_zero hv)))
  simp only [rubi04_05_07Rule004SecPowerRewritingAbsoluteBase,bareNestedRealPowerReduction,
    rubi04_05_07Rule004SecPowerRewriting,nestedTrigBase, DefinedWithPowers,evalWithPowers,Expr.closed,
    Bool.false_eq_true, false_and, false_or, and_true, true_and, Toolkit.real_pow_eq, Real.rpow_two,
    Function.update_self, Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"), String.reduceEq, ite_true, ite_false, one_mul,
    zero_add, neg_one_mul, TrigAndExpLaws.real.sec_eq, even_two.neg_pow]
  exact ⟨⟨hv,hp⟩,hq⟩

end OSR.Rubi
