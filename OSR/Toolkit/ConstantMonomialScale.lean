module

public import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.IntegralScaledFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # A constant scale for a monomial with any weight -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- Either the order is integral or the scale is positive real. A defined
source power already implies a nonzero scale. -/
def constantMonomialScaleConditions : List Condition :=
  [.or (.int (.var "m")) (.gt (.var "e") (.int 0))]

/-- The only multiplication of complex powers used by the rule: either both
powers are integer powers, or positive scaling preserves the complex argument. -/
private theorem complex_monomial_scale {E : HeadInterpretation ℂ} {a z p : ℂ}
    (ha : a ≠ 0) (h : (∃ j : ℤ, p = j) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a)
    (hd : (PowerExtension.complexWithHeads E).powDefined (a * z) p) :
    let P := PowerExtension.complexWithHeads E
    P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p := by
  let L := InterpretationLaws.complexWithHeads E
  rcases h with hi | hpos
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨hz, hprod⟩ := L.integral_scaled_power rfl hd |>.2
    exact ⟨L.pow.int_defined _ _ ha, hz, by simpa only [add_zero, L.pow.pow_int] using hprod 0⟩
  · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, hpos.2.2, Complex.ext rfl hpos.2.1⟩
    have hz := right_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨Or.inl (Or.inl (by simpa using hr)), ?_, ?_⟩
    · rcases hd with hs | ⟨-, k, hk⟩
      · refine Or.inl ?_
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        simpa [hr, hr.ne'] using hs
      · exact Or.inr ⟨hz, k, hk⟩
    · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
        Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ← Complex.exp_add,
        Complex.ofReal_log hr.le]
      ring_nf

/-- In `∫ (e x)^m W(x) dx` the weight keeps exactly its own domain. In particular
none of its powers, nor any trigonometric function in it, is split. -/
theorem constant_monomial_scale_holds_complex (E : HeadInterpretation ℂ) (W : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" constantMonomialScaleConditions
      (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) W)
      (.app2 .mul (.pow (.var "e") (.var "m")) (.var "I1"))
      [("I1", .app2 .mul (.pow (.var "x") (.var "m")) W)] := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hx => ?_) (fun env _ x y _ _ => ?_)
  · have he := hx.1
    slope_values [constantMonomialScaleConditions] at hc he
    have he0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ he)
    obtain ⟨hC, hX, hv⟩ := complex_monomial_scale (E := E) he0 hc he
    refine ⟨⟨⟨⟨trivial, trivial, .inr hX⟩, hx.2⟩, trivial⟩, ⟨trivial, trivial, .inr hC⟩, ?_⟩
    simp only [exprValue, Expr.closed, Function.update_of_ne, Function.update_self, String.reduceEq,
      ne_eq, not_false_eq_true, ite_true, ite_false, hv, mul_assoc]
  · simp [exprValue, Expr.closed]

/-- A negative-coordinate witness with integer monomial order and varying weight. -/
noncomputable def constantMonomialScaleEnv (cotangent : Bool) : String → ℂ
  | "a" => 2
  | "c" => if cotangent then (Real.pi : ℂ) / 2 - 1 else -1
  | "e" => -1
  | "m" => 3
  | "n" | "p" => 2
  | _ => 1

macro "constant_monomial_scale_instance" r:ident old:ident : tactic => `(tactic| (
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [constantMonomialScaleEnv, $r:ident]
  all_goals norm_num [constantMonomialScaleConditions, $old:ident, undefinedAtZerosOf, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, Complex.cpow_ofNat, Complex.mem_slitPlane_iff, constantMonomialScaleEnv,
    Function.update, ← Complex.ofReal_div, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.tan_ofReal_re,
    Complex.cot]
  all_goals exact ⟨2, by norm_num⟩))

end OSR.Toolkit
