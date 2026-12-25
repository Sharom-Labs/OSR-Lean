module

public import OSR.Toolkit.FactorSlope
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section

/-! # Locally constant products of powers, from the logarithmic derivatives of the bases

`HasLogarithmicDerivativeAt f l t` says that `f` is not 0 at `t` and has the logarithmic derivative `l` there.  The bases may have absolute values,
as in the forms of rules over ℝ (`HasLogarithmicDerivativeAt.abs`). -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `U^p/Z^r` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_pow_div_pow_eq_zero (L : InterpretationLaws I P) {U Z : 𝕜 → 𝕜} {b c p r t : 𝕜} (hU : HasLogarithmicDerivativeAt U b t) (hZ : HasLogarithmicDerivativeAt Z c t)
    (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r) (h : p * b = r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul (hZ.pow L dZ).inv).hasDerivAt_zero (by linear_combination h)

/-- `X^q U^p/Z^r` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_pow_mul_pow_div_pow_eq_zero (L : InterpretationLaws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : HasLogarithmicDerivativeAt X a t) (hU : HasLogarithmicDerivativeAt U b t)
    (hZ : HasLogarithmicDerivativeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : q * a + p * b = r * c) :
    HasDerivAt (fun v => P.pow (X v) q * P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  (((hX.pow L dX).mul (hU.pow L dU)).mul (hZ.pow L dZ).inv).hasDerivAt_zero (by linear_combination h)

/-- `U^p/(X^q Z^r)` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_pow_div_pow_mul_pow_eq_zero (L : InterpretationLaws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : HasLogarithmicDerivativeAt X a t) (hU : HasLogarithmicDerivativeAt U b t)
    (hZ : HasLogarithmicDerivativeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : p * b = q * a + r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (X v) q * P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul ((hX.pow L dX).mul (hZ.pow L dZ)).inv).hasDerivAt_zero (by linear_combination h)

/-! The bases of these rules and their derivatives. -/

theorem hasDerivAt_one_add_mul_div (c d t : 𝕜) : HasDerivAt (fun v => 1 + c * v * d⁻¹) (c * d⁻¹) t := by
  simpa using (((hasDerivAt_id' t).const_mul c).mul_const d⁻¹).const_add 1

theorem hasDerivAt_one_add_div_mul (c d : 𝕜) {t : 𝕜} (h : t ≠ 0) :
    HasDerivAt (fun v => 1 + c * (d * v)⁻¹) (-(c * d⁻¹ * (t ^ 2)⁻¹)) t := by
  have := ((hasDerivAt_inv h).const_mul (c * d⁻¹)).const_add 1
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

theorem hasDerivAt_const_add_div_sq (c d : 𝕜) {t : 𝕜} (h : t ≠ 0) :
    HasDerivAt (fun v => c + d * (v ^ 2)⁻¹) (-(2 * d * (t ^ 3)⁻¹)) t := by
  refine ((((hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 h)).const_mul d).const_add c).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- `|f|` has the logarithmic derivative of `f`. -/
theorem HasLogarithmicDerivativeAt.abs (E : HeadInterpretation ℝ) {f : ℝ → ℝ} {l t : ℝ} (h : HasLogarithmicDerivativeAt f l t) :
    HasLogarithmicDerivativeAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .abs (f v)) l t := by
  refine ⟨abs_ne_zero.2 h.1, ((hasDerivAt_abs h.1).comp t h.2).congr_deriv ?_⟩
  change _ = |f t| * l
  rw [← mul_assoc, sign_mul_self]

/-- A rule with one integral in its result, off its cuts.  The functions of the integrand keep their domains, so the cut of an
`arctan` or a logarithm in the integrand need not be left out. -/
theorem holdsForAllExponentsWithHeads_one_integral_reduction_off_cuts {hs : List HeadSemantics} {r : CalculusRule} {n : String} {H e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = []) (hi : r.integrals = [(n, H)])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) r.body ∧
        ∀ e ∈ r.offCutComplex, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∈
          Complex.slitPlane) →
      ∃ (A φ : ℂ → ℂ) (A' : ℂ),
        (∀ v z : ℂ, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update (fun k => if k = n then z else env k) "x" v) r.result = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" t) H ∧
        (∀ z : ℂ, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update (fun k => if k = n then z else env k) "x" t) r.result) ∧
        A' + φ t * exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" t) H =
          exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" t) r.body) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  have key : ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" r.conditions
      (undefinedOnBranchCutsOf r.body (e :: es)) r.result r.integrals := by
    rw [hi]
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
    obtain ⟨A, φ, A', g1, g2, g3, g4, g5, g6⟩ := h E hE env hc t (hF'.mono fun v hv =>
      ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (hv.2 e (h3 ▸ he)).2⟩)
    refine ⟨A, φ, A', g1, g2, g3, g4, g5, g6.trans ?_⟩
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  have ht := hthin E
  rw [h3] at ht ⊢
  refine ⟨by rw [h2]; exact ht, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact key

/-! The last step: the factor cancels the powers that the new integral has. -/

section Cancel
variable {F : Type} [Field F] {x y z : F}

theorem mul_ratio_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : F} : 0 + x * y * z⁻¹ * (u * x⁻¹ * z * e) = u * y * e := by
  field_simp; ring

theorem ratio_mul_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : F} : 0 + y * (x * z)⁻¹ * (u * x * z * e) = u * y * e := by
  field_simp; ring

theorem ratio_cancel (hz : z ≠ 0) {u e : F} : 0 + y * z⁻¹ * (u * z * e) = u * y * e := by field_simp; ring

theorem zero_add_div_mul_cancel_without_factor (hz : z ≠ 0) {e : F} : 0 + y * z⁻¹ * (z * e) = y * e := by field_simp; ring

end Cancel

end OSR.Toolkit
