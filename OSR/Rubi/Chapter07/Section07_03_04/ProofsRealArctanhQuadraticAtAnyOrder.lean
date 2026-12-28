module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RealPowerValues

@[expose] public noncomputable section

/-! # Normalize the quadratic on the real arctanh domain at any order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_arctanh_quadratic_pos {c x : ℝ}
    (h : FieldInterpretation.real.fnDefined .arctanh (c * x)) : 0 < 1 + -c^2 * x^2 := by
  obtain ⟨h₁, h₂⟩ := (real_arctanh_defined_iff _).1 h
  nlinarith [mul_pos (show 0 < 1 + c*x by linarith) (show 0 < 1 - c*x by linarith)]

private theorem real_arctanh_square_scale {d v : ℝ} (hd : 0 < d) (hv : 0 < v) (q : ℝ) :
    d ^ (q + 1 * 2⁻¹) * √v * (√(d*v))⁻¹ * v ^ q = (d*v)^q := by
  rw [Real.rpow_add hd, Real.sqrt_mul hd.le, Real.mul_rpow hd.le hv.le]
  have h : d ^ (1 * 2⁻¹ : ℝ) = √d := by rw [Real.sqrt_eq_rpow]; norm_num
  rw [h]
  field_simp [Real.sqrt_ne_zero'.2 hd, Real.sqrt_ne_zero'.2 hv]

def rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder : CalculusRule :=
  { rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
    id := "integration.rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:56"
    offCutComplex := []
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .defined (.app1 .ln (.var "d"))] }

def rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_reduction (E : HeadInterpretation ℝ) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.conditions rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.conditions F' rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.result rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.integrals := by
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder] at hc hF hz ⊢
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hF hz ⊢
  have hd : 0 < env "d" := exprValue_pos_of_ln_defined_real hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  have e0 : d + e * x ^ 2 = d * (1 + (-1 * c ^ 2) * x ^ 2) := by linear_combination x^2 * hc.1
  have hv : 0 < 1 + (-1 * c ^ 2) * x ^ 2 := by
    convert real_arctanh_quadratic_pos (c := c) (x := x) (by tauto) using 1; ring
  have hu := e0.symm ▸ mul_pos hd hv
  have u0 := ne_of_gt hu
  have v0 := ne_of_gt hv
  have ru : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (d + e * x ^ 2) 2 :=
    (real_root_defined_two_iff _).2 hu.le
  have rv : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + (-1 * c ^ 2) * x ^ 2) 2 :=
    (real_root_defined_two_iff _).2 hv.le
  have d1 : (PowerExtension.realWithHeads E).powDefined d (q + 1 * 2⁻¹) := .inl hd
  have h5 : (PowerExtension.realWithHeads E).pow d (q + 1 * 2⁻¹) *
      (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * c ^ 2 * x ^ 2) 2 *
      ((FieldInterpretation.real.withHeadInterpretation E).root (d + e * x ^ 2) 2)⁻¹ *
      (PowerExtension.realWithHeads E).pow (1 + -1 * c ^ 2 * x ^ 2) q =
      (PowerExtension.realWithHeads E).pow (d + e * x ^ 2) q := by
    change d ^ (q + 1 * 2⁻¹) * √(1 + -1 * c ^ 2 * x ^ 2) * (√(d + e * x ^ 2))⁻¹ *
      (1 + -1 * c ^ 2 * x ^ 2) ^ q = (d + e * x ^ 2)^q
    rw [e0]; exact real_arctanh_square_scale hd hv q
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹) * l
  · linear_combination ((PowerExtension.realWithHeads E).pow ((a + (b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh ((c * x))))) (p)) * h5

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads], fun E _ => rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_reduction E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF _ => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder] at hx ⊢
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hx ⊢
  exact .inl (by
    convert real_arctanh_quadratic_pos (c := env "c") (x := x) (by tauto) using 1; ring)

def rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder : CalculusRule :=
  { rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
    id := "integration.rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:120"
    offCutComplex := []
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .defined (.app1 .ln (.var "d"))] }

def rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_reduction (E : HeadInterpretation ℝ) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.conditions rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.conditions F' rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.result rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.integrals := by
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder] at hc hF hz ⊢
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hc hF hz ⊢
  have hd : 0 < env "d" := exprValue_pos_of_ln_defined_real hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "q" = q at *
  have e0 : d + e * x ^ 2 = d * (1 + (-1 * c ^ 2) * x ^ 2) := by linear_combination x^2 * hc.1
  have hv : 0 < 1 + (-1 * c ^ 2) * x ^ 2 := by
    convert real_arctanh_quadratic_pos (c := c) (x := x) (by tauto) using 1; ring
  have hu := e0.symm ▸ mul_pos hd hv
  have u0 := ne_of_gt hu
  have v0 := ne_of_gt hv
  have ru : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (d + e * x ^ 2) 2 :=
    (real_root_defined_two_iff _).2 hu.le
  have rv : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (1 + (-1 * c ^ 2) * x ^ 2) 2 :=
    (real_root_defined_two_iff _).2 hv.le
  have d1 : (PowerExtension.realWithHeads E).powDefined d (q + 1 * 2⁻¹) := .inl hd
  have h5 : (PowerExtension.realWithHeads E).pow d (q + 1 * 2⁻¹) *
      (FieldInterpretation.real.withHeadInterpretation E).root (1 + -1 * c ^ 2 * x ^ 2) 2 *
      ((FieldInterpretation.real.withHeadInterpretation E).root (d + e * x ^ 2) 2)⁻¹ *
      (PowerExtension.realWithHeads E).pow (1 + -1 * c ^ 2 * x ^ 2) q =
      (PowerExtension.realWithHeads E).pow (d + e * x ^ 2) q := by
    change d ^ (q + 1 * 2⁻¹) * √(1 + -1 * c ^ 2 * x ^ 2) * (√(d + e * x ^ 2))⁻¹ *
      (1 + -1 * c ^ 2 * x ^ 2) ^ q = (d + e * x ^ 2)^q
    rw [e0]; exact real_arctanh_square_scale hd hv q
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹) * l
  · linear_combination ((PowerExtension.realWithHeads E).pow x (env "m")) * ((PowerExtension.realWithHeads E).pow ((a + (b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh ((c * x))))) (p)) * h5

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder.heads], fun E _ => rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_reduction E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF _ => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder] at hx ⊢
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hx ⊢
  exact .inl (by
    convert real_arctanh_quadratic_pos (c := env "c") (x := x) (by tauto) using 1; ring)

/-- A constant quadratic of value two and order one third, at a positive source point. -/
def realArctanhQuadraticSample (s : String) : ℝ :=
  if s = "q" then 1/3 else if s = "d" then 2 else if s = "c" then 0 else if s = "e" then 0 else if s = "b" then 0 else 1

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_instance_real :
    let R := rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder
    let env := realArctanhQuadraticSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) R.body := by
  simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, realArctanhQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, PowerExtension.real, FieldInterpretation.real, Real.artanh,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]; norm_num
  exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 rfl, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    ⟨by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩,
    .inl (by change (0 : ℝ) < 1 + 0 * _; simp)⟩

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder_instance_real :
    let R := rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder
    let env := realArctanhQuadraticSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) R.body := by
  simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAtAnyRealOrder, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, realArctanhQuadraticSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, PowerExtension.real, FieldInterpretation.real, Real.artanh,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]; norm_num
  exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 rfl, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    ⟨by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩,
    .inl (by change (0 : ℝ) < 1 + 0 * _; simp)⟩

end OSR.Rubi
