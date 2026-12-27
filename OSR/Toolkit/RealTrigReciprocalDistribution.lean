module

public import OSR.Toolkit.RealDistributedPowerFactors
public import OSR.Toolkit.RealReciprocalTrigFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Redistribute paired sine–cosecant and tangent–cotangent powers. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The direct function of a reciprocal pair. -/
def reciprocalPairDirect : Bool → UnaryOperation
  | false => .sin
  | true => .tan

/-- The reciprocal function of the pair. -/
def reciprocalPairInverse : Bool → UnaryOperation
  | false => .csc
  | true => .cot

/-- The source's first power base. -/
def distributedDirectBase (tangent : Bool) : Expr :=
  .app2 .mul (.var "g") (nestedTrigBase (reciprocalPairDirect tangent))

/-- The source's second power base. -/
def distributedInverseBase (tangent : Bool) : Expr :=
  .app2 .add (.var "c") (.app2 .mul (.var "d") (nestedTrigBase (reciprocalPairInverse tangent)))

/-- The reciprocal is cleared from the second base. -/
def distributedClearedBase (tangent : Bool) : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "c") (nestedTrigBase (reciprocalPairDirect tangent)))

private def directValue (tangent : Bool) : ℝ → ℝ := if tangent then Real.tan else Real.sin

private def inverseValue (tangent : Bool) (z : ℝ) : ℝ :=
  FieldInterpretation.real.fn (reciprocalPairInverse tangent) z

private def DirectDomain (tangent : Bool) (z : ℝ) : Prop := if tangent then Real.cos z ≠ 0 else True

private theorem inverseValue_eq (tangent : Bool) (z : ℝ) (hc : DirectDomain tangent z) :
    inverseValue tangent z = (directValue tangent z)⁻¹ := by
  cases tangent
  · exact TrigAndExpLaws.real.csc_eq _
  · have hc : Real.cos z ≠ 0 := hc
    change FieldInterpretation.real.fn .cot z = (Real.tan z)⁻¹
    rw [TrigAndExpLaws.real.cot_eq,Real.tan_eq_sin_div_cos,inv_div,div_eq_mul_inv]
    rfl

private theorem direct_continuousAt (tangent : Bool) (z : ℝ) (hc : DirectDomain tangent z) :
    ContinuousAt (directValue tangent) z := by
  cases tangent
  · exact Real.continuous_sin.continuousAt
  · exact Real.continuousAt_tan.2 hc

private theorem inverse_continuousAt (tangent : Bool) (z : ℝ) (hs : Real.sin z ≠ 0) :
    ContinuousAt (inverseValue tangent) z := by
  cases tangent
  · change ContinuousAt (FieldInterpretation.real.fn .csc) z
    rw [show FieldInterpretation.real.fn .csc = fun v => (Real.sin v)⁻¹ from funext TrigAndExpLaws.real.csc_eq]
    exact Real.continuous_sin.continuousAt.inv₀ hs
  · change ContinuousAt (FieldInterpretation.real.fn .cot) z
    rw [show FieldInterpretation.real.fn .cot = fun v => Real.cos v * (Real.sin v)⁻¹ from funext TrigAndExpLaws.real.cot_eq]
    exact Real.continuous_cos.continuousAt.mul (Real.continuous_sin.continuousAt.inv₀ hs)

private theorem direct_defined (tangent : Bool) (env : String → ℝ) :
    DefinedWithPowers .real .real env (nestedTrigBase (reciprocalPairDirect tangent)) ↔
      DirectDomain tangent (env "e" + env "f" * env "x") := by
  cases tangent <;> simp only [nestedTrigBase,reciprocalPairDirect,DefinedWithPowers,evalWithPowers,and_true,true_and] <;> rfl

private theorem inverse_defined (tangent : Bool) (env : String → ℝ) :
    DefinedWithPowers .real .real env (nestedTrigBase (reciprocalPairInverse tangent)) ↔
      Real.sin (env "e" + env "f" * env "x") ≠ 0 := by
  cases tangent <;> simp only [nestedTrigBase,reciprocalPairInverse,DefinedWithPowers,evalWithPowers,and_true,true_and] <;> rfl

private theorem direct_eval (tangent : Bool) (env : String → ℝ) :
    evalWithPowers .real .real env (nestedTrigBase (reciprocalPairDirect tangent)) =
      directValue tangent (env "e" + env "f" * env "x") := by cases tangent <;> rfl

private theorem inverse_eval (tangent : Bool) (env : String → ℝ) :
    evalWithPowers .real .real env (nestedTrigBase (reciprocalPairInverse tangent)) =
      inverseValue tangent (env "e" + env "f" * env "x") := by cases tangent <;> rfl

theorem reciprocal_pair_factor_replacement (tan : Bool) :
    RealPowerFactorReplacement
      (.app2 .mul (.pow (distributedDirectBase tan) (.var "p")) (.pow (distributedInverseBase tan) (.var "n")))
      (.app2 .mul (.pow (.app1 .abs (distributedDirectBase tan)) (.app2 .sub (.var "p") (.var "n")))
        (absoluteParameterPower (distributedClearedBase tan) "n")) := by
  intro env t
  dsimp only
  simp only [distributedDirectBase, distributedInverseBase, distributedClearedBase, absoluteParameterPower,
    DefinedWithPowers,evalWithPowers,Expr.closed,Bool.and_false,Bool.false_eq_true,false_and,false_or,true_and,and_true,
    Function.update_self, Toolkit.real_interpretation_abs_eq, Toolkit.real_abs_defined, Toolkit.real_pow_eq,
    direct_defined, inverse_defined, direct_eval, inverse_eval,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "g" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x")]
  let z (v : ℝ) := env "e" + env "f" * v
  let D (v : ℝ) := directValue tan (z v)
  let U (v : ℝ) := env "g" * D v
  let V (v : ℝ) := env "c" + env "d" * inverseValue tan (z v)
  let W (v : ℝ) := env "d" + env "c" * D v
  rintro ⟨⟨hd,hu⟩,hs,hv⟩
  have hU0 : U t ≠ 0 := ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hu)
  have hg : env "g" ≠ 0 := left_ne_zero_of_mul hU0
  have hD0 : D t ≠ 0 := right_ne_zero_of_mul hU0
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  have hD : ContinuousAt D t := ContinuousAt.comp (f := z) (x := t) (direct_continuousAt tan _ hd) hz
  have hU : ContinuousAt U t := hD.const_mul _
  have hI := ContinuousAt.comp (f := z) (x := t) (inverse_continuousAt tan _ hs) hz
  have hV : ContinuousAt V t := (hI.const_mul _).const_add _
  have hDom : ∀ᶠ v in 𝓝 t, DirectDomain tan (z v) := by
    cases tan
    · exact .of_forall fun _ => trivial
    · exact (Real.continuous_cos.continuousAt.comp hz).eventually_ne hd
  have hW : ∀ᶠ v in 𝓝 t, U v * V v = env "g" * W v := by
    filter_upwards [hDom,hD.eventually_ne hD0] with v hd hn
    dsimp only [U,V,W,D] at hn ⊢
    rw [inverseValue_eq _ _ hd]
    field_simp [hn]
    ring
  obtain ⟨K,hK⟩ := eventually_distributed_power_factors hU hV hu hv hg hW
  refine ⟨K,?_⟩
  filter_upwards [hDom,hK] with v hd ⟨hu,hw,he⟩ _
  exact ⟨⟨⟨hd,(real_pow_defined_iff _ _).2 (.inl (abs_pos.2 hu))⟩,hd,
    (real_pow_defined_iff _ _).2 (.inl (abs_pos.2 hw))⟩,
    mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hu) _) (Real.rpow_pos_of_pos (abs_pos.2 hw) _),he⟩

/-- Sample with a negative direct function, so the signed cleared base has no square root. -/
def ReciprocalDistributionExample (r : CalculusRule) : Prop :=
  let env : String → ℝ := fun s => if s = "e" then -Real.pi/4 else if s = "g" then -1 else
    if s = "c" then 0 else if s = "d" then -1 else if s = "p" then 2 else if s = "n" then 1/2 else
    if s = "a" then 3 else 1
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) r.body

/-- The same sample works for both pairs. Its cleared base is the constant `-1`. -/
theorem reciprocal_distribution_example (r : CalculusRule) (tan : Bool) (hs : r.conditions = [])
    (hb : r.body = separatedPowerProduct (.pow (distributedDirectBase tan) (.var "p"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (nestedTrigBase (reciprocalPairDirect tan)))) (.var "m"))
      (.pow (distributedInverseBase tan) (.var "n"))) : ReciprocalDistributionExample r := by
  let z (v : ℝ) := -Real.pi/4 + v
  let D (v : ℝ) := directValue tan (z v)
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hR : 0 < Real.sqrt 2 / 2 := by positivity
  have hR1 : Real.sqrt 2 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs0 : Real.sin (z 0) ≠ 0 := by
    simp only [z,add_zero,neg_div,Real.sin_neg,Real.sin_pi_div_four,neg_ne_zero]; exact hR.ne'
  have hc0 : Real.cos (z 0) ≠ 0 := by
    simp only [z,add_zero,neg_div,Real.cos_neg,Real.cos_pi_div_four]; exact hR.ne'
  have hDom : ∀ᶠ v in 𝓝 0, DirectDomain tan (z v) := by
    cases tan
    · exact .of_forall fun _ => trivial
    · exact (Real.continuous_cos.continuousAt.comp hz).eventually_ne hc0
  have hDt : DirectDomain tan (z 0) := by cases tan <;> trivial
  have hD : ContinuousAt D 0 := ContinuousAt.comp (f := z) (x := (0:ℝ)) (direct_continuousAt _ _ hDt) hz
  have hD0 : D 0 < 0 := by
    cases tan
    · change Real.sin (-Real.pi/4 + 0) < 0
      rw [add_zero,neg_div,Real.sin_neg,Real.sin_pi_div_four]; exact neg_neg_of_pos hR
    · change Real.tan (-Real.pi/4 + 0) < 0
      rw [add_zero,neg_div,Real.tan_neg,Real.tan_pi_div_four]; norm_num
  have hW0 : 0 < 3 + D 0 := by
    cases tan
    · change 0 < 3 + Real.sin (-Real.pi/4 + 0)
      rw [add_zero,neg_div,Real.sin_neg,Real.sin_pi_div_four]; linarith only [hR1]
    · change 0 < 3 + Real.tan (-Real.pi/4 + 0)
      rw [add_zero,neg_div,Real.tan_neg,Real.tan_pi_div_four]; norm_num
  refine ⟨by simp [hs], ?_⟩
  filter_upwards [hDom,(Real.continuous_sin.continuousAt.comp hz).eventually_ne hs0,
    hD.eventually_lt_const hD0,(hD.const_add 3).eventually_const_lt hW0] with v hd hvS hvD hvW
  have hp : PowerExtension.real.powDefined (-D v) 2 := (real_pow_defined_iff _ _).2 (.inl (neg_pos.mpr hvD))
  have hm : PowerExtension.real.powDefined (3 + D v) 1 := (real_pow_defined_iff _ _).2 (.inl hvW)
  have hn : PowerExtension.real.powDefined (-(inverseValue tan (z v))) (1/2) := by
    rw [inverseValue_eq _ _ hd]
    exact (real_pow_defined_iff _ _).2 (.inl (neg_pos.mpr (inv_lt_zero.mpr hvD)))
  simp only [hb,separatedPowerProduct,distributedDirectBase,distributedInverseBase,DefinedWithPowers,
    evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, and_true,
    direct_defined,inverse_defined,direct_eval,inverse_eval,Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "g" ≠ "x"), Function.update_of_ne (by decide : "m" ≠ "x"),
    Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    String.reduceEq,ite_true,ite_false,one_mul,neg_one_mul,zero_add]
  exact ⟨⟨⟨hd,hp⟩,hd,hm⟩,hvS,hn⟩

end OSR.Toolkit
