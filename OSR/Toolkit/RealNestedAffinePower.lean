module

public import OSR.Toolkit.RealNestedPowerReduction
public import OSR.Toolkit.RealTrigProductPowers
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Nested powers of a scaled trigonometric base with an affine weight. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The source affine power, carried unchanged. -/
def nestedAffineTrigWeight (k : TrigMonomial) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (nestedTrigBase k.op))) (.var "m")

private theorem nestedTrigBase_eval (k : TrigMonomial) (env : String → ℝ) :
    evalWithPowers .real .real env (nestedTrigBase k.op) = k.value (env "e" + env "f" * env "x") := by
  cases k <;> rfl

private def TrigNonPole (z : ℝ) : TrigMonomial → Prop
  | .sin | .cos => True
  | .tan | .sec => Real.cos z ≠ 0
  | .cot | .csc => Real.sin z ≠ 0

private theorem nestedTrigBase_defined (k : TrigMonomial) (env : String → ℝ) :
    DefinedWithPowers .real .real env (nestedTrigBase k.op) ↔ TrigNonPole (env "e" + env "f" * env "x") k := by
  cases k <;> simp only [nestedTrigBase, TrigMonomial.op, DefinedWithPowers, evalWithPowers, and_true, true_and] <;> rfl

/-- A scaled trigonometric expression is continuous at every point where it has a value. -/
theorem nestedTrigBase_scaled_cont (k : TrigMonomial) (d : String) (hd : d ≠ "x")
    (env : String → ℝ) (t : ℝ)
    (h : TermIsDefined .real .real (Function.update env "x" t) (.app2 .mul (.var d) (nestedTrigBase k.op))) :
    ContinuousAt (fun v => exprValue .real .real (Function.update env "x" v)
      (.app2 .mul (.var d) (nestedTrigBase k.op))) t := by
  let z (v : ℝ) := env "e" + env "f" * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  have hD := (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h
  have hD := (nestedTrigBase_defined k _).1 hD.2
  simp only [Function.update_self, Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "f" ≠ "x")] at hD
  simp only [← (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
    evalWithPowers, nestedTrigBase_eval, Function.update_self, Function.update_of_ne hd,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x")]
  change ContinuousAt (fun v => env d * (k.value ∘ z) v) t
  refine ContinuousAt.const_mul ?_ _
  cases k with
  | sin => exact Real.continuous_sin.continuousAt.comp hz
  | cos => exact Real.continuous_cos.continuousAt.comp hz
  | tan => exact ContinuousAt.comp (f := z) (x := t) (Real.continuousAt_tan.2 hD) hz
  | cot =>
    change ContinuousAt (fun v => FieldInterpretation.real.fn .cot (z v)) t
    simp only [TrigAndExpLaws.real.cot_eq]
    exact (Real.continuous_cos.continuousAt.comp hz).mul ((Real.continuous_sin.continuousAt.comp hz).inv₀ hD)
  | sec =>
    change ContinuousAt (fun v => FieldInterpretation.real.fn .sec (z v)) t
    simp only [TrigAndExpLaws.real.sec_eq]
    exact (Real.continuous_cos.continuousAt.comp hz).inv₀ hD
  | csc =>
    change ContinuousAt (fun v => FieldInterpretation.real.fn .csc (z v)) t
    simp only [TrigAndExpLaws.real.csc_eq]
    exact (Real.continuous_sin.continuousAt.comp hz).inv₀ hD

/-- The same witness works for all affine weights: `a = 3`, `p = 2`, `n = -5/3`, and other scales `1`. -/
def NestedAffineTrigExample (r : CalculusRule) (phase : ℝ) : Prop :=
  let env : String → ℝ := fun s => if s = "e" then phase else if s = "p" then 2 else
    if s = "n" then -5/3 else if s = "a" then 3 else if s = "d" then -1 else 1
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    ∀ᶠ v : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update env "x" v) r.body

/-- The square makes the nested power meaningful near a negative trigonometric value. -/
theorem nestedAffineTrigExample (r : CalculusRule) (k : TrigMonomial) (phase : ℝ) (h : r.conditions = [])
    (hb : r.body = .app2 .mul (nestedAffineTrigWeight k)
      (nestedRealPower (.app2 .mul (.var "d") (nestedTrigBase k.op)) (.var "c") (.var "p") (.var "n")))
    (hs0 : Real.sin phase ≠ 0) (hc0 : Real.cos phase ≠ 0) (hl : 0 < 3 + k.value phase) : NestedAffineTrigExample r phase := by
  let z (v : ℝ) := phase + v
  have hz : ContinuousAt z 0 := continuousAt_id.const_add _
  have hz0 : z 0 = phase := by simp [z]
  have hs : Real.sin (z 0) ≠ 0 := by rwa [hz0]
  have hc : Real.cos (z 0) ≠ 0 := by rwa [hz0]
  have hK : k.value (z 0) ≠ 0 := abs_pos.1 (by
    rw [k.abs_value]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hs) _) (Real.rpow_pos_of_pos (abs_pos.2 hc) _))
  have hL : 0 < 3 + k.value (z 0) := by rwa [hz0]
  refine ⟨by simp [h], ?_⟩
  filter_upwards [(Real.continuous_sin.continuousAt.comp hz).eventually_ne hs,
    (Real.continuous_cos.continuousAt.comp hz).eventually_ne hc,
    ((k.continuousAt hs hc).comp hz).eventually_ne hK,
    (((k.continuousAt hs hc).comp hz).const_add 3).eventually_const_lt hL] with v hvS hvC hvK hvL
  have hd : TrigNonPole (z v) k := by cases k <;> trivial
  have hP : PowerExtension.real.powDefined (-k.value (z v)) 2 :=
    (real_pow_defined_iff _ _).2 (.inr ⟨neg_ne_zero.mpr hvK,2,by norm_num⟩)
  have hN : PowerExtension.real.powDefined (k.value (z v) ^ (2:ℕ)) (-5/3) :=
    (real_pow_defined_iff _ _).2 (.inl (sq_pos_of_ne_zero hvK))
  have hM : PowerExtension.real.powDefined (3 + k.value (z v)) 1 :=
    (real_pow_defined_iff _ _).2 (.inl hvL)
  simp only [hb, nestedRealPower, nestedAffineTrigWeight, DefinedWithPowers, evalWithPowers, Expr.closed,
    Bool.false_eq_true, false_and, false_or, true_and, and_true, Toolkit.real_pow_eq, Real.rpow_two,
    nestedTrigBase_defined, nestedTrigBase_eval, Function.update_self,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x"), Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"), String.reduceEq, ite_true, ite_false, one_mul, neg_one_mul, even_two.neg_pow]
  exact ⟨⟨hd,hM⟩,⟨hd,hP⟩,hN⟩

/-- Flatten without introducing an artificial weight when the input is one power. -/
def bareNestedRealPowerReduction (r : CalculusRule) (w : Expr) (b p m : String) : CalculusRule :=
  let H := flattenedRealPower w (.var p) (.var m)
  let F := nestedRealPower w (.var b) (.var p) (.var m)
  { r with
    id := r.id ++ "AbsoluteBase"
    conditions := []
    excluded := []
    offCutReal := []
    offCutComplex := []
    result := .app2 .mul (.app2 .div F H) (.var "I1")
    integrals := [("I1", H)] }

/-- The unweighted reduction uses the same locally constant quotient as the weighted reduction. -/
theorem bareNestedRealPowerReduction_holds (r : CalculusRule) (w : Expr) (b p m : String)
    (bx : b ≠ "x") (px : p ≠ "x") (mx : m ≠ "x") (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = nestedRealPower w (.var b) (.var p) (.var m))
    (hC : ∀ env t, TermIsDefined .real .real (Function.update env "x" t) w →
      ContinuousAt (fun v => exprValue .real .real (Function.update env "x" v) w) t)
    (hClean : containsNoIntegral ["I1"] (.app2 .div (nestedRealPower w (.var b) (.var p) (.var m))
      (flattenedRealPower w (.var p) (.var m))) = true) :
    (bareNestedRealPowerReduction r w b p m).HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents, bareNestedRealPowerReduction, hs,hx,hF]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide,hClean⟩ ?_
  intro env _ t ht
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  let W v := evalWithPowers .real .real (Function.update env "x" v) w
  simp only [nestedRealPower, TermIsDefined, exprValue, Function.update_of_ne bx, Function.update_of_ne px,
    Function.update_of_ne mx, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and,
    Toolkit.real_pow_eq, ← (he _ _).1] at ht
  obtain ⟨K,hK⟩ := eventually_nested_power_eq_abs (w := W) (b := env b) (p := env p) (m := env m)
    (by simpa only [W,(he _ _).1] using hC env t ht.1.1) ht.1.2 ht.2
  refine ⟨K, ?_⟩
  filter_upwards [hK] with v ⟨hp,hval⟩ hsrc
  simp only [flattenedRealPower, nestedRealPower, AllIntegrandsDefined, ← (he _ _).2, ← (he _ _).1,
    DefinedWithPowers, evalWithPowers, Function.update_of_ne bx, Function.update_of_ne px, Function.update_of_ne mx,
    real_interpretation_abs_eq, real_abs_defined, Toolkit.real_pow_eq, Expr.closed, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, false_and, false_or, true_and, and_true] at hsrc ⊢
  have hpos := abs_pos.2 (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hsrc.1.2))
  have Hdef := (real_pow_defined_iff |W v| (env m * env p)).2 (.inl hpos)
  refine ⟨⟨hsrc.1.1,Hdef⟩,⟨hsrc,⟨hsrc.1.1,Hdef⟩,hp.ne'⟩,?_,hval.symm⟩
  exact (div_eq_iff hp.ne').2 hval

/-- Flatten the trailing power with the leading factor unchanged. -/
def trailingNestedRealPowerReduction (r : CalculusRule) (w : Expr) (b p m : String) (q : Expr) : CalculusRule :=
  let H := flattenedRealPower w (.var p) (.var m)
  let F := nestedRealPower w (.var b) (.var p) (.var m)
  { r with
    id := r.id ++ "AbsoluteBase"
    conditions := []
    excluded := []
    offCutReal := []
    offCutComplex := []
    result := .app2 .mul (.app2 .div F H) (.var "I1")
    integrals := [("I1", .app2 .mul q H)] }

/-- The trailing factor has the same locally constant quotient as the bare power. -/
theorem trailingNestedRealPowerReduction_holds (r : CalculusRule) (w : Expr) (b p m : String) (q : Expr)
    (bx : b ≠ "x") (px : p ≠ "x") (mx : m ≠ "x") (hs : r.shape = .antiderivRec) (hx : r.x = "x")
    (hF : r.body = .app2 .mul q (nestedRealPower w (.var b) (.var p) (.var m)))
    (hC : ∀ env t, TermIsDefined .real .real (Function.update env "x" t) w →
      ContinuousAt (fun v => exprValue .real .real (Function.update env "x" v) w) t)
    (hClean : containsNoIntegral ["I1"] (.app2 .div (nestedRealPower w (.var b) (.var p) (.var m))
      (flattenedRealPower w (.var p) (.var m))) = true) :
    (trailingNestedRealPowerReduction r w b p m q).HoldsForAllExponents .real := by
  simp only [CalculusRule.HoldsForAllExponents, trailingNestedRealPowerReduction, hs,hx,hF]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide,hClean⟩ ?_
  intro env _ t ht
  have he := InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff
  let W v := evalWithPowers .real .real (Function.update env "x" v) w
  have ht := ht.2
  simp only [nestedRealPower, TermIsDefined, exprValue, Function.update_of_ne bx, Function.update_of_ne px,
    Function.update_of_ne mx, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and,
    Toolkit.real_pow_eq, ← (he _ _).1] at ht
  obtain ⟨K,hK⟩ := eventually_nested_power_eq_abs (w := W) (b := env b) (p := env p) (m := env m)
    (by simpa only [W,(he _ _).1] using hC env t ht.1.1) ht.1.2 ht.2
  refine ⟨K, ?_⟩
  filter_upwards [hK] with v ⟨hp,hval⟩ hsrc
  simp only [flattenedRealPower, nestedRealPower, AllIntegrandsDefined, ← (he _ _).2, ← (he _ _).1,
    DefinedWithPowers, evalWithPowers, Function.update_of_ne bx, Function.update_of_ne px, Function.update_of_ne mx,
    real_interpretation_abs_eq, real_abs_defined, Toolkit.real_pow_eq, Expr.closed, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, false_and, false_or, true_and, and_true] at hsrc ⊢
  have hpos := abs_pos.2 (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hsrc.2.1.2))
  have Hdef := (real_pow_defined_iff |W v| (env m * env p)).2 (.inl hpos)
  refine ⟨⟨hsrc.1,hsrc.2.1.1,Hdef⟩,⟨hsrc.2,⟨hsrc.2.1.1,Hdef⟩,hp.ne'⟩, (div_eq_iff hp.ne').2 hval, ?_⟩
  rw [hval]
  ring

end OSR.Toolkit
