module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.RealNestedPowerReduction
public import OSR.Toolkit.RealTrigProductPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues

/-! # Flatten nested tangent and cotangent powers without the positive-base guard. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The affine phase in both factors. -/
def tangentWithReciprocalBase (k : TrigMonomial) : Expr :=
  .app1 k.op (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))

/-- The carried power of a linear combination of secant or cosecant. -/
def tangentWithReciprocalWeight (k : TrigMonomial) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (tangentWithReciprocalBase k))) (.var "n")

private theorem tangentWithReciprocalBase_eval (k : TrigMonomial) (env : String → ℝ) :
    evalWithPowers .real .real env (tangentWithReciprocalBase k) = k.value (env "c" + env "d" * env "x") := by
  cases k <;> rfl

private theorem tangentWithReciprocalBase_defined (k : TrigMonomial) (env : String → ℝ) :
    DefinedWithPowers .real .real env (tangentWithReciprocalBase k) ↔
      (match k with
      | .sin | .cos => True
      | .tan | .sec => Real.cos (env "c" + env "d" * env "x") ≠ 0
      | .cot | .csc => Real.sin (env "c" + env "d" * env "x") ≠ 0) := by
  cases k <;> simp only [tangentWithReciprocalBase, TrigMonomial.op, DefinedWithPowers, evalWithPowers, and_true, true_and] <;> rfl

/-- Witness with the trigonometric base negative, but its square and the carried base positive. -/
def NestedTangentExample (r : CalculusRule) : Prop :=
  let env : String → ℝ := fun s => if s = "c" then -Real.pi/4 else if s = "p" then 2 else
    if s = "m" then -5/3 else if s = "a" then 3 else 1
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) r.body

private theorem nestedTangentExample (r : CalculusRule) (k l : TrigMonomial) (h : r.conditions = [])
    (hb : r.body = .app2 .mul (nestedRealPower (tangentWithReciprocalBase k) (.var "e") (.var "p") (.var "m"))
      (tangentWithReciprocalWeight l))
    (hk : k.value (-Real.pi / 4) ≠ 0) (hl : 0 < 3 + l.value (-Real.pi/4)) : NestedTangentExample r := by
  let z (v : ℝ) := -Real.pi/4 + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hs0 : Real.sin (z 0) ≠ 0 := by
    simp only [z, add_zero, neg_div, Real.sin_neg, Real.sin_pi_div_four, neg_ne_zero]; exact hR.ne'
  have hc0 : Real.cos (z 0) ≠ 0 := by
    simp only [z, add_zero, neg_div, Real.cos_neg, Real.cos_pi_div_four]; exact hR.ne'
  have hw : 0 < 3 + l.value (z 0) := by simpa only [z,add_zero] using hl
  refine ⟨by simp [h], ?_⟩
  filter_upwards [(Real.continuous_sin.continuousAt.comp hz).eventually_ne hs0,
    (Real.continuous_cos.continuousAt.comp hz).eventually_ne hc0,
    ((k.continuousAt hs0 hc0).comp hz).eventually_ne (by simpa only [Function.comp_apply,z,add_zero] using hk),
    (((l.continuousAt hs0 hc0).comp hz).const_add 3).eventually_const_lt hw] with v hvS hvC hvK hvL
  have hd (j : TrigMonomial) : match j with
    | .sin | .cos => True
    | .tan | .sec => Real.cos (z v) ≠ 0
    | .cot | .csc => Real.sin (z v) ≠ 0 := by cases j <;> trivial
  have hP : PowerExtension.real.powDefined (k.value (z v)) 2 :=
    (real_pow_defined_iff _ _).2 (.inr ⟨hvK,2,by norm_num⟩)
  have hM : PowerExtension.real.powDefined (k.value (z v) ^ (2:ℕ)) (-5/3) :=
    (real_pow_defined_iff _ _).2 (.inl (sq_pos_of_ne_zero hvK))
  have hN : PowerExtension.real.powDefined (3 + l.value (z v)) 1 :=
    (real_pow_defined_iff _ _).2 (.inl hvL)
  simp only [hb, nestedRealPower, tangentWithReciprocalWeight, DefinedWithPowers, evalWithPowers, Expr.closed,
    Bool.false_eq_true, false_and, false_or, true_and, and_true, Toolkit.real_pow_eq, Real.rpow_two,
    tangentWithReciprocalBase_defined, tangentWithReciprocalBase_eval, Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    String.reduceEq, ite_true, ite_false, one_mul]
  exact ⟨⟨⟨hd k,hP⟩,hM⟩,hd l,hN⟩

private theorem tangentWithReciprocalBase_cont (k : TrigMonomial) (hk : k = .tan ∨ k = .cot)
    (env : String → ℝ) (x : ℝ)
    (h : TermIsDefined .real .real (Function.update env "x" x) (tangentWithReciprocalBase k)) :
    ContinuousAt (fun v => exprValue .real .real (Function.update env "x" v) (tangentWithReciprocalBase k)) x := by
  simp only [← (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2,
    tangentWithReciprocalBase_defined, Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x")] at h
  simp only [← (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
    tangentWithReciprocalBase_eval, Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x")]
  have hz : ContinuousAt (fun v => env "c" + env "d" * v) x := (continuousAt_id.const_mul _).const_add _
  rcases hk with rfl | rfl
  · change ContinuousAt (Real.tan ∘ (fun v => env "c" + env "d" * v)) x
    exact ContinuousAt.comp (f := fun v => env "c" + env "d" * v) (x := x) (Real.continuousAt_tan.2 h) hz
  · change ContinuousAt (fun v => FieldInterpretation.real.fn .cot (env "c" + env "d" * v)) x
    simp only [TrigAndExpLaws.real.cot_eq]
    exact (Real.continuous_cos.continuousAt.comp hz).mul ((Real.continuous_sin.continuousAt.comp hz).inv₀ h)

/-- Use the absolute tangent base in the flattened power. -/
def rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting
    (tangentWithReciprocalBase .tan) "e" "p" "m" (tangentWithReciprocalWeight .sec) none

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAbsoluteBase_holds_real :
    rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl
    (tangentWithReciprocalBase_cont .tan (.inl rfl)) (by decide)

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAbsoluteBase_instance :
    NestedTangentExample rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingAbsoluteBase := by
  refine nestedTangentExample _ .tan .sec rfl rfl ?_ ?_
  · change Real.tan (-Real.pi/4) ≠ 0
    rw [neg_div,Real.tan_neg,Real.tan_pi_div_four]; norm_num
  · change 0 < 3 + FieldInterpretation.real.fn .sec (-Real.pi/4)
    rw [TrigAndExpLaws.real.sec_eq]
    change 0 < 3 + (Real.cos (-Real.pi/4))⁻¹
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]
    positivity

/-- Use the absolute cotangent base in the flattened power. -/
def rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAbsoluteBase : CalculusRule :=
  nestedRealPowerReduction rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting
    (tangentWithReciprocalBase .cot) "e" "p" "m" (tangentWithReciprocalWeight .csc) none

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAbsoluteBase_holds_real :
    rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  nestedRealPowerReduction_holds _ _ _ _ _ _ _ (by decide) (by decide) (by decide) rfl rfl rfl
    (tangentWithReciprocalBase_cont .cot (.inr rfl)) (by decide)

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAbsoluteBase_instance :
    NestedTangentExample rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingAbsoluteBase := by
  refine nestedTangentExample _ .cot .csc rfl rfl ?_ ?_
  · change FieldInterpretation.real.fn .cot (-Real.pi/4) ≠ 0
    rw [TrigAndExpLaws.real.cot_eq]
    change Real.cos (-Real.pi/4) * (Real.sin (-Real.pi/4))⁻¹ ≠ 0
    rw [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact mul_ne_zero (by positivity) (inv_ne_zero (neg_ne_zero.mpr (by positivity)))
  · change 0 < 3 + FieldInterpretation.real.fn .csc (-Real.pi/4)
    rw [TrigAndExpLaws.real.csc_eq]
    change 0 < 3 + (Real.sin (-Real.pi/4))⁻¹
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_four, inv_neg]
    have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have h : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h' : (1:ℝ)/2 < Real.sqrt 2/2 := by linarith
    have hh := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/2) h'
    rw [one_div, one_div] at hh
    have hHalf : (1/2:ℝ)⁻¹ = 2 := by norm_num
    rw [hHalf] at hh
    linarith only [hh]

end OSR.Rubi
