module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Extending an integration identity across thin complex cuts

The old theorem supplies a frequent equality near each point. The new proof
supplies local definedness and regularity, so the equality holds at the point.
No extension is made through a pole or through a discontinuous branch.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

/-- A derivative identity on a set accumulating at `t` extends to `t` when the
primitive is analytic there and the proposed derivative is continuous there. -/
theorem hasDerivAt_of_frequently_hasDerivAt {F G : ℂ → ℂ} {t : ℂ}
    (hF : ContinuousAt F t) (hG : AnalyticAt ℂ G t)
    (h : ∃ᶠ v in 𝓝 t, HasDerivAt G (F v) v) : HasDerivAt G (F t) t := by
  have he := tendsto_nhds_unique_of_frequently_eq hG.deriv.continuousAt hF (h.mono fun _ hv => hv.deriv)
  exact hG.differentiableAt.hasDerivAt.congr_deriv he

/-- Remove all listed cuts of an antiderivative on a subdomain where its actual
result is defined and analytic and its integrand is continuous. -/
theorem antiderivative_holds_across_thin_complex_cuts {x : String}
    {cs ds : List Condition} {F G : Expr} {es : List Expr}
    {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (hcs : ∀ env : String → ℂ, (∀ c ∈ ds, ConditionHoldsWithPowers I P env c) →
      ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (ht : BranchCutsAreThin I P x cs F es)
    (hold : AntiderivativeHoldsForAllExponents I P x cs (undefinedOnBranchCutsOf F es) G)
    (hlocal : ∀ env : String → ℂ, (∀ c ∈ ds, ConditionHoldsWithPowers I P env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) G) ∧
        ContinuousAt (fun v => evalWithPowers I P (Function.update env x v) F) t ∧
        AnalyticAt ℂ (fun v => evalWithPowers I P (Function.update env x v) G) t) :
    AntiderivativeHoldsForAllExponents I P x ds F G := by
  intro env hc t hF
  obtain ⟨hd, hFc, hGa⟩ := hlocal env hc t hF
  have ha := hcs env hc
  refine ⟨hd, hasDerivAt_of_frequently_hasDerivAt hFc hGa ((ht env ha t hF).mono fun v hv => ?_)⟩
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using (hold env ha v hv).2

/-- Remove all listed cuts of a reduction `F = (C * ∫ H)'` when the factors have
their values at the cut, `C` is analytic there, and `F` and `H` are continuous.
The old theorem can be tested with two affine functions of slope `H(v)`, one
with value `0` at `v` and one with value `1`. This proves `C * H = F` and `C' = 0`
separately without assuming any antiderivative of `H` across the cut. -/
theorem reduction_holds_across_thin_complex_cuts_of_factor
    {cs ds : List Condition} {F C H : Expr} {n : String} {es : List Expr}
    {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (L : InterpretationLaws I P)
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hcs : ∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (ht : BranchCutsAreThin I P "x" cs F es)
    (hold : ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F es) (.app2 .mul C (.var n)) [(n,H)])
    (hlocal : ∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) →
      TermIsDefined I P (Function.update env "x" t) C ∧ TermIsDefined I P (Function.update env "x" t) H ∧
      AnalyticAt ℂ (fun v => exprValue I P (Function.update env "x" v) C) t ∧
      ContinuousAt (fun v => exprValue I P (Function.update env "x" v) H) t ∧
      ContinuousAt (fun v => exprValue I P (Function.update env "x" v) F) t) :
    ReductionHoldsForAllExponents I P "x" ds F (.app2 .mul C (.var n)) [(n,H)] := by
  refine L.reduction_holds_of_factor_derivative_zero hn fun env hc t hnF => ?_
  obtain ⟨hCd,hHd,hCa,hHc,hFc⟩ := hlocal env hc t hnF
  let f := fun v => exprValue I P (Function.update env "x" v) F
  let c := fun v => exprValue I P (Function.update env "x" v) C
  let g := fun v => exprValue I P (Function.update env "x" v) H
  have hf : ∃ᶠ v in 𝓝 t, deriv c v = 0 ∧ c v * g v = f v := by
    refine ((ht env (hcs env hc) t (hnF.mono fun v hv =>
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).and_eventually hCa.eventually_analyticAt).mono ?_
    rintro v ⟨hv, hca⟩
    have key (a : ℂ) : deriv c v * a + c v * g v = f v := by
      let φ := fun (_ : String) (w : ℂ) => a + g v * (w-v)
      have hφ : HasDerivAt (φ n) (g v) v := by
        simpa [φ] using (((hasDerivAt_id v).sub_const v).const_mul (g v)).const_add a
      have hd := (hold env (hcs env hc) v hv).2 φ (by
        intro i hi
        obtain rfl := List.mem_singleton.1 hi
        simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using hφ)
      have he : HasDerivAt (fun w => c w * φ n w) (f v) v := by
        have hr := hd.2
        simp only [List.map_cons, List.map_nil, (L.evalWithPowers_mul_integral_variable hn env φ _).1,
          evalWithPowers_undefinedOnBranchCutsOf] at hr
        simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using hr
      have he' := (hca.differentiableAt.hasDerivAt.mul hφ).unique he
      simpa [φ] using he'
    have h0 : c v * g v = f v := by simpa using key 0
    exact ⟨by simpa [h0] using key 1, h0⟩
  have h0 := tendsto_nhds_unique_of_frequently_eq hCa.deriv.continuousAt continuousAt_const (hf.mono fun _ h => h.1)
  have h1 := tendsto_nhds_unique_of_frequently_eq (hCa.continuousAt.mul hHc) hFc (hf.mono fun _ h => h.2)
  exact ⟨⟨hHd,trivial⟩, hCd, hCa.differentiableAt.hasDerivAt.congr_deriv h0, h1⟩

/-- A defined power with constant exponent is analytic in its base, including
on the negative real axis when the exponent is an integer. -/
theorem analyticAt_cpow_const_of_defined {f : ℂ → ℂ} {t q : ℂ} {E : HeadInterpretation ℂ}
    (hf : AnalyticAt ℂ f t) (hq : (PowerExtension.complexWithHeads E).powDefined (f t) q) :
    AnalyticAt ℂ (fun z => (f z) ^ q) t := by
  rcases hq with h | ⟨h, k, rfl⟩
  · exact hf.cpow analyticAt_const h
  · rw [show (fun z => (f z) ^ (k : ℂ)) = f ^ k by funext z; exact Complex.cpow_intCast _ _]
    exact hf.zpow (n := k) h

end OSR.Toolkit
