module

public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rules whose result has a logarithm that the integrand does not have

Over ℂ the points on the cut of that logarithm are left out, and the proof may use that every listed
expression is off its cut (`holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point`, `holdsForAllExponentsWithHeads_awayFromBranchCuts_one_integral_near_point`).  Over ℝ the logarithm is
`ln|v|`.  `IsLogarithmOn` is what a proof for both needs. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `g` is a logarithm at the values that satisfy `S`. -/
structure IsLogarithmOn (g : 𝕜 → 𝕜) (S : 𝕜 → Prop) : Prop where
  ne : ∀ u, S u → u ≠ 0
  deriv : ∀ u, S u → HasDerivAt g u⁻¹ u

/-- `ln|v|` over ℝ. -/
theorem IsLogarithmOn.real_ln_abs (E : HeadInterpretation ℝ) :
    IsLogarithmOn (fun v => (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v)) (· ≠ 0) where
  ne _ h := h
  deriv u h := by
    simp only [ln_abs_real]
    exact Real.hasDerivAt_log h

/-- `ln(v)` over ℂ, off its cut. -/
theorem IsLogarithmOn.complex_away_from_log_cut (E : HeadInterpretation ℂ) : IsLogarithmOn (complexAwayFromLogCut E).ln (· ∈ Complex.slitPlane) where
  ne _ h := Complex.slitPlane_ne_zero h
  deriv _ h := Complex.hasDerivAt_log h

/-- The derivative of `g(Y)`. -/
theorem IsLogarithmOn.comp {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) {Y : 𝕜 → 𝕜} {Y' t : 𝕜} (hY : HasDerivAt Y Y' t)
    (h : S (Y t)) : HasDerivAt (fun v => g (Y v)) ((Y t)⁻¹ * Y') t :=
  (G.deriv _ h).comp t hY

/-- One more cut `e`, from the derivative of `e` off the other cuts. -/
theorem branchCutsAreThin_cons_of_deriv {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F e : Expr} {es : List Expr}
    (h1 : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F es)
    (h : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F ∧
        ∀ e ∈ es, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e ∈
          Complex.slitPlane) →
      ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e ∧
        HasDerivAt (fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e)
          (f' v) v ∧ f' v ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F (e :: es) :=
  branchCutsAreThin_cons h1 (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e' he => by
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    obtain ⟨f', hf⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => by
      obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e he).2⟩)
    refine ⟨hf.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1, f', nhdsWithin_le_nhds (hf.mono fun v hv => ⟨?_, hv.2.2⟩)⟩
    simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using hv.2.1)

/-- Nothing left out. -/
theorem branchCutsAreThin_nil {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F : Expr} :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F [] :=
  fun _ _ _ hF => hF.eventually_nhds.frequently

/-- A rule with one integral in its result, from the derivative of the result near one point. -/
theorem InterpretationLaws.recurrence_one_at {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {x n : String} {F G H : Expr}
    {env : String → 𝕜} {t : 𝕜}
    (h : ∀ᶠ t in 𝓝 t, ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
        (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = n then z else env k) x v) G = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        TermIsDefined I P (Function.update env x t) H ∧
        (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = n then z else env k) x t) G) ∧
        A' + φ t * exprValue I P (Function.update env x t) H = exprValue I P (Function.update env x t) F) :
    (∀ i ∈ [(n, H)], ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ [(n, H)], HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env ([(n, H)].map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env ([(n, H)].map (·.1)) Φ x v) G)
              (evalWithPowers I P (Function.update env x t) F) t := by
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, assignmentWithIntegralValues env [n] Φ x v =
      Function.update (fun k => if k = n then Φ n v else env k) x v := by
    intro Φ v
    unfold assignmentWithIntegralValues
    congr 1
    funext k
    by_cases k1 : k = n
    · simp [k1]
    · simp [k1]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact h.mono fun v ⟨_, _, _, _, _, _, h1, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h1
  · obtain ⟨_, _, _, _, _, _, _, hG, _⟩ := hv
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hG _)
  · obtain ⟨A, φ, A', e, hA, hφ, -, -, hv⟩ := h.self_of_nhds
    have k1 := hΦ (n, H) (by simp)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ H).1] at k1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, ← hv]
    refine ((hA.fun_add (hφ.fun_mul k1)).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (e v _)

variable {hs : List HeadSemantics} {r : CalculusRule}

/-- A rule without an integral in its result, off the cuts of the result. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (hr : (decide (r.shape = .antideriv) && satisfiesOffCutRequirements r) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (complexAwayFromLogCut E) (powerAwayFromLogCut E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      ∃ (A : ℂ → ℂ) (A' : ℂ), HasDerivAt A A' t ∧
        exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) r.body = A' ∧
        ∀ᶠ v in 𝓝 t, TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.result ∧
          exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.result = A v) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_result hr hsup hthin fun E hE env hc t hF hcut => by
    have L := InterpretationLaws.complex_away_from_log_cut E
    obtain ⟨A, A', hA, e, hG⟩ := h E hE env (L.allConditionsHold_of_conditions hc) t (by
      filter_upwards [hF, hcut] with v h1 h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ h2 e he⟩)
    exact L.hasDerivAt_evalWithPowers_of_hasDerivAt hA e hG

/-- A rule with one integral in its result, off the cuts of the result. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_one_integral_near_point {n : String} {H : Expr}
    (hr : (decide (r.shape = .antiderivRec) && satisfiesOffCutRequirements r) = true) (hi : r.integrals = [(n, H)])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (complexAwayFromLogCut E) (powerAwayFromLogCut E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      ∃ (A φ : ℂ → ℂ) (A' : ℂ),
        (∀ v z : ℂ, exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E)
          (Function.update (fun k => if k = n then z else env k) r.x v) r.result = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) H ∧
        (∀ z : ℂ, TermIsDefined (complexAwayFromLogCut E) (powerAwayFromLogCut E)
          (Function.update (fun k => if k = n then z else env k) r.x t) r.result) ∧
        A' + φ t * exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) H =
          exprValue (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env r.x t) r.body) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence hr hsup hthin fun E hE env hc t hF hcut => by
    have L := InterpretationLaws.complex_away_from_log_cut E
    rw [hi]
    refine L.recurrence_one_at ?_
    filter_upwards [hF.eventually_nhds, hcut.eventually_nhds] with s h1 h2
    refine h E hE env (L.allConditionsHold_of_conditions hc) s ?_
    filter_upwards [h1, h2] with v h3 h4
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h3, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ h4 e he⟩

end OSR.Toolkit
