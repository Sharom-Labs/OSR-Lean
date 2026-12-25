module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# The arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)` for all `w` except on the lower half of the cut of the arctangent
(`w = -i y` with `y ≥ 1`), where the principal value taken there has the other sign.  So a rule that splits an arctangent in this
way needs only the cut `1 - i w`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem arctan_eq_logs {w : ℂ} (h1 : 1 + Complex.I * w ≠ 0) (h2 : 1 - Complex.I * w ∈ Complex.slitPlane) :
    Complex.arctan w = Complex.I * 2⁻¹ * Complex.log (1 - Complex.I * w) - Complex.I * 2⁻¹ * Complex.log (1 + Complex.I * w) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + Complex.I * w := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - Complex.I * w := ⟨_, rfl⟩
  have huv : u + v = 2 := by rw [hu, hv]; ring
  rw [← hu] at h1 ⊢
  rw [← hv] at h2 ⊢
  have v0 := Complex.slitPlane_ne_zero h2
  have ha : -Real.pi < Complex.arg u - Complex.arg v ∧ Complex.arg u - Complex.arg v ≤ Real.pi := by
    have hi : v.im = -u.im := by have := congrArg Complex.im huv; simp at this; linarith
    rcases lt_trichotomy u.im 0 with h0 | h0 | h0
    · obtain ⟨-, -, -, h3, h4⟩ := arg_bounds_of_add_eq_two (u := v) (v := u) (by rw [add_comm, huv]) (by linarith)
      constructor <;> linarith [Real.pi_pos, (arg_bounds_of_add_eq_two (u := v) (v := u) (by rw [add_comm, huv]) (by linarith)).1]
    · have h3 : 0 < v.re := h2.resolve_right fun h => h (by rw [hi, h0, neg_zero])
      rw [Complex.arg_eq_zero_iff.2 ⟨h3.le, by rw [hi, h0, neg_zero]⟩, sub_zero]
      exact ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    · obtain ⟨h3, -, -, h4, h5⟩ := arg_bounds_of_add_eq_two huv h0
      constructor <;> linarith [Real.pi_pos]
  have him : (Complex.log u - Complex.log v).im = Complex.arg u - Complex.arg v := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
  rw [Complex.arctan, show (1 + w * Complex.I) / (1 - w * Complex.I) = Complex.exp (Complex.log u - Complex.log v) by
    rw [Complex.exp_sub, Complex.exp_log h1, Complex.exp_log v0, hu, hv, mul_comm w], Complex.log_exp (him ▸ ha.1) (him ▸ ha.2)]
  ring

/-- `(i/2) n₁ - (i/2) n₂`. -/
abbrev halfImaginaryUnitTimesDifference (n₁ n₂ : String) : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var n₁))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var n₂))

/-- A rule over ℂ that writes the integrand as `(i/2) H₁ - (i/2) H₂`, where this holds off the listed cuts. -/
theorem holdsForAllExponentsWithHeads_halfImaginaryUnitTimesDifference {hs : List HeadSemantics} {r : CalculusRule} {n₁ n₂ : String} {H₁ H₂ : Expr}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hn : n₁ ≠ n₂ ∧ n₁ ≠ r.x ∧ n₂ ≠ r.x)
    (hG : r.result = halfImaginaryUnitTimesDifference n₁ n₂) (hH : r.integrals = [(n₁, H₁), (n₂, H₂)])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs) (hi : Heads.imaginaryUnit ∈ hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.head ⟨"nums1", "i"⟩ [] = Complex.I → E.headDefined ⟨"nums1", "i"⟩ [] → ∀ env : String → ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body →
      (∀ e ∈ r.offCutComplex, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e ∈ Complex.slitPlane) →
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H₁ ∧
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H₂ ∧
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.body =
          Complex.I * 2⁻¹ * exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H₁ -
            Complex.I * 2⁻¹ * exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env H₂) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_recurrence hr hsup hthin fun E hE => ?_
  obtain ⟨hi1, hi2⟩ := imaginaryUnit_complex hi hE
  have L := InterpretationLaws.complexWithHeads E
  replace hi1 : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi1
  replace hi2 : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi2
  have a1 : ∀ env, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.head ⟨"nums1", "i"⟩ (.args [])) = Complex.I :=
    fun env => by read_rule; exact hi1
  have a2 : ∀ env, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.head ⟨"nums1", "i"⟩ (.args [])) :=
    fun env => by read_rule; exact hi2
  have key : ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) r.x r.conditions
      (undefinedOnBranchCutsOf r.body r.offCutComplex) (halfImaginaryUnitTimesDifference n₁ n₂) [(n₁, H₁), (n₂, H₂)] := by
    refine L.two_integral_reduction_holds hn.1 fun env _ t hF => ?_
    have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex r.body r.offCutComplex).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)
    obtain ⟨d1, d2, e⟩ := h E hi1 hi2 _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1) fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ e).1 ▸ (h1.2 e he).2
    refine ⟨fun _ => 0, fun _ => Complex.I * 2⁻¹, fun _ => -(Complex.I * 2⁻¹), 0, fun v z₁ z₂ => ?_, hasDerivAt_const _ _,
      hasDerivAt_const _ _, hasDerivAt_const _ _, d1, d2, fun z₁ z₂ => ?_, ?_⟩
    · simp only [exprValue, a1, Function.update_of_ne hn.2.1, Function.update_of_ne hn.2.2, ite_eq_right hn.1.symm, ite_true]
      push_cast
      ring
    · simp [TermIsDefined, exprValue, a2]
    · have h2 : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t)
          (undefinedOnBranchCutsOf r.body r.offCutComplex) = exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env r.x t) r.body := by
        rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      rw [h2, e]
      ring
  intro env hc t hF
  have := key env hc t (hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body r.offCutComplex).2 hv)
  simpa only [hG, hH, evalWithPowers_undefinedOnBranchCutsOf] using this

/-- A cut is thin where the listed expression has a derivative that is not zero, at every point. -/
theorem branchCutsAreThin_of_deriv {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F e : Expr}
    (h : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs → ∀ v : ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F →
      ∃ f' : ℂ, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e ∧
        HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e) f' v ∧ f' ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F [e] :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc _ hF => by
    classical
    refine ⟨fun v => if hv : TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F then
      (h env hc v hv).choose else 0, hF.mono fun v hv => ?_⟩
    simp only [dite_eq_left hv.1]
    exact (h env hc v hv.1).choose_spec

/-- `arctan_eq_logs` in the interpretation, for an arctangent with a value. -/
theorem arctan_eq_half_I_ln_sub_ln_of_defined {E : HeadInterpretation ℂ} {w : ℂ} (hA : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined w)
    (h : 1 + -1 * Complex.I * w ∈ Complex.slitPlane) :
    (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (1 + -1 * Complex.I * w) ∧ (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (1 + Complex.I * w) ∧
      (FieldInterpretation.complex.withHeadInterpretation E).arctan w = Complex.I * 2⁻¹ * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * Complex.I * w) -
        Complex.I * 2⁻¹ * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + Complex.I * w) := by
  have h1 : 1 + Complex.I * w ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hA (by linear_combination (1 - Complex.I * w) * h0 + w ^ 2 * Complex.I_sq)
  have e : 1 + -1 * Complex.I * w = 1 - Complex.I * w := by ring
  rw [e] at h ⊢
  exact ⟨Complex.slitPlane_ne_zero h, h1, arctan_eq_logs h1 h⟩

end OSR.Toolkit
