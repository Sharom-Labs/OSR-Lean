module

public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Analysis.Complex.CauchyIntegral
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules with a weight, off the branch cut over ℂ

A result such as `(b u) ^ p / u ^ p ∫ …` has a weight with the derivative zero. Over ℂ this holds
for every `b` and `p`, except at points where `u` is on the branch cut of the power.

* `holdsForAllExponentsWithHeads_off_cuts_of_complexAwayFromLogCut`: a rule off its cuts, from a proof that may use that the expressions
  left out are off the cut;
* `ReductionHoldsForAllExponents.plain`: a rule without integrals in its result, from the statement for
  reductions;
* `hasDerivAt_scaled_pow_div_pow_eq_zero`, `hasDerivAt_pow_mul_reciprocal_pow_eq_zero`: `(b u) ^ p / u ^ p` and `u ^ p (d / u) ^ p` have the
  derivative zero.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut {E : HeadInterpretation ℂ} {env : String → ℂ} (F : Expr) (es : List Expr) :
    DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env (undefinedOnBranchCutsOf F es) ↔
      DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env F ∧
        ∀ e ∈ es, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e ∧
          evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e ∈ Complex.slitPlane :=
  definedWithPowers_undefinedOnBranchCutsOf (Off := (· ∈ Complex.slitPlane))
    (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int) F es

/-- **A rule off its branch cuts over ℂ**, from a proof in `complexAwayFromLogCut` for the integrand without the
cuts, if the expressions left out are always defined where the integrand is. -/
theorem holdsForAllExponentsWithHeads_off_cuts_of_complexAwayFromLogCut {hs : List HeadSemantics} {r : CalculusRule}
    (hr : (decide (r.shape = .antiderivRec) && satisfiesOffCutRequirements r) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (hdef : ∀ E : HeadInterpretation ℂ, ∀ env : String → ℂ, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env r.body →
      ∀ e ∈ r.offCutComplex, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e)
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) r.x r.conditions
      (undefinedOnBranchCutsOf r.body r.offCutComplex) r.result r.integrals) : r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence hr hsup hthin fun E _ env hcs t hF hD => by
    obtain ⟨h1, h2⟩ := h E env hcs t (by
      filter_upwards [hF, hD] with v hv hv'
      exact (definedWithPowers_undefinedOnBranchCutsOf_complexAwayFromLogCut _ _).2 ⟨hv, fun e he => ⟨hdef E _ hv e he, hv' e he⟩⟩)
    exact ⟨h1, fun Φ hΦ => by simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h2 Φ hΦ⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A rule without integrals in its result, from the statement for reductions with fewer
conditions. -/
theorem ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals {x : String} {cs cs' : List Condition} {F G : Expr}
    (h : ReductionHoldsForAllExponents I P x cs F G []) (hcs : ∀ c ∈ cs, c ∈ cs') :
    AntiderivativeHoldsForAllExponents I P x cs' F G := fun env hc t hF => by
  simpa [assignmentWithIntegralValues] using (h env (fun c hx => hc c (hcs c hx)) t hF).2 (fun _ _ => 0) (by simp)

/-- `(b f) ^ p / f ^ p` has the derivative zero where both powers are defined. -/
theorem hasDerivAt_scaled_pow_div_pow_eq_zero (L : InterpretationLaws I P) {b p t f' : 𝕜} {f : 𝕜 → 𝕜} (hf : HasDerivAt f f' t)
    (h1 : P.powDefined (b * f t) p) (h2 : P.powDefined (f t) p) :
    HasDerivAt (fun w => P.pow (b * f w) p * (P.pow (f w) p)⁻¹) 0 t := by
  have ha := L.pow.ne_zero _ _ h1
  have h0 := L.pow.ne_zero _ _ h2
  have hb := L.alg.ne_zero _ _ h2
  have d1 := L.hasDerivAt_pow_comp (hf.const_mul b) (.inr h1)
  have d2 := (L.hasDerivAt_pow_comp hf (.inr h2)).fun_inv hb
  refine (d1.fun_mul d2).congr_deriv ?_
  rw [L.pow.pow_eq_pow_mul_zpow (p := p) (q := p + -1) (-1) ha (by push_cast; rfl),
    L.pow.pow_eq_pow_mul_zpow (p := p) (q := p + -1) (-1) h0 (by push_cast; rfl)]
  simp only [zpow_neg_one]
  generalize P.pow (b * f t) p = A
  generalize P.pow (f t) p = B at hb ⊢
  generalize f t = u at ha h0 ⊢
  have hb' := left_ne_zero_of_mul ha
  field_simp
  ring

/-- `f ^ p (d / f) ^ p` has the derivative zero where both powers are defined. -/
theorem hasDerivAt_pow_mul_reciprocal_pow_eq_zero (L : InterpretationLaws I P) {d p t f' : 𝕜} {f : 𝕜 → 𝕜} (hf : HasDerivAt f f' t)
    (h1 : P.powDefined (d * (f t)⁻¹) p) (h2 : P.powDefined (f t) p) :
    HasDerivAt (fun w => P.pow (f w) p * P.pow (d * (f w)⁻¹) p) 0 t := by
  have ha := L.pow.ne_zero _ _ h1
  have h0 := L.pow.ne_zero _ _ h2
  have d1 := L.hasDerivAt_pow_comp ((hf.fun_inv h0).const_mul d) (.inr h1)
  refine ((L.hasDerivAt_pow_comp hf (.inr h2)).fun_mul d1).congr_deriv ?_
  rw [L.pow.pow_eq_pow_mul_zpow (p := p) (q := p + -1) (-1) ha (by push_cast; rfl),
    L.pow.pow_eq_pow_mul_zpow (p := p) (q := p + -1) (-1) h0 (by push_cast; rfl)]
  simp only [zpow_neg_one]
  generalize P.pow (d * (f t)⁻¹) p = A
  generalize P.pow (f t) p = B
  generalize f t = u at ha h0 ⊢
  have hd := left_ne_zero_of_mul ha
  field_simp
  ring

/-- `sin (a + b x)` varies for `b ≠ 0`. -/
theorem hasNonzeroDerivativeNear_sin (a : ℂ) {b : ℂ} (hb : b ≠ 0) (t : ℂ) :
    HasNonzeroDerivativeNear t fun v => Complex.sin (a + b * v) := by
  have hd : Differentiable ℂ fun v => Complex.sin (a + b * v) := by fun_prop
  refine .of_not_eventually_const (.of_forall fun v => hd v) fun h => ?_
  have key := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (analyticOnNhd_const (v := Complex.sin (a + b * t))) h
  have h1 := congrFun key (-a / b)
  have h2 := congrFun key ((Real.pi / 2 - a) / b)
  have e1 : a + b * (-a / b) = 0 := by field_simp; ring
  have e2 : a + b * ((Real.pi / 2 - a) / b) = Real.pi / 2 := by field_simp; ring
  simp only [e1, e2, Complex.sin_zero, Complex.sin_pi_div_two] at h1 h2
  exact one_ne_zero (h2.trans h1.symm)

end OSR.Toolkit
