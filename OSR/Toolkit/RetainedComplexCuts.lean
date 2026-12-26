module

public import OSR.Toolkit.AnalyticPowerExpressions
import OSR.Toolkit.AcrossThinCuts
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Extending a reduction while retaining other cuts -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

section RetainedCuts

variable {I : FieldInterpretation ℂ} {P : PowerExtension I} {ρ : String → ℂ}
  {es ks : List Expr} {F : Expr}

private theorem cut_domain (es : List Expr) :
    DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F es) ↔
      DefinedWithPowers I P ρ F ∧ ∀ e ∈ es, DefinedWithPowers I P ρ e ∧
        P.powDefined (evalWithPowers I P ρ e) (1 / 2) :=
  definedWithPowers_undefinedOnBranchCutsOf (fun _ => Iff.rfl) F es

private theorem cut_domain_subset (hk : ks ⊆ es)
    (h : DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F es)) :
    DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F ks) :=
  (cut_domain ks).2 ⟨(cut_domain es).1 h |>.1, fun e he => (cut_domain es).1 h |>.2 e (hk he)⟩

private theorem cut_domain_twice (hk : ks ⊆ es) :
    DefinedWithPowers I P ρ (undefinedOnBranchCutsOf (undefinedOnBranchCutsOf F ks) es) ↔
      DefinedWithPowers I P ρ (undefinedOnBranchCutsOf F es) := by
  constructor
  · intro h
    obtain ⟨hks, hes⟩ := (cut_domain (F := undefinedOnBranchCutsOf F ks) es).1 h
    exact (cut_domain es).2 ⟨(cut_domain ks).1 hks |>.1, hes⟩
  · intro h
    exact (cut_domain (F := undefinedOnBranchCutsOf F ks) es).2
      ⟨cut_domain_subset hk h, (cut_domain es).1 h |>.2⟩

/-- Retaining fewer cuts and restricting the parameters preserves thinness. -/
theorem branchCutsAreThin_of_subset {x : String} {cs ds : List Condition}
    (hk : ks ⊆ es)
    (hcs : ∀ env : String → ℂ, (∀ c ∈ ds, ConditionHoldsWithPowers I P env c) →
      ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (ht : BranchCutsAreThin I P x cs F es) : BranchCutsAreThin I P x ds F ks := by
  intro env hc t hF
  exact (ht env (hcs env hc) t hF).mono fun _ h => h.mono fun _ => cut_domain_subset hk

/-- Extend a single-factor reduction across some cuts, retaining any others.
The local hypotheses only need to hold on the domain of the new integrand. -/
theorem reduction_holds_retaining_complex_cuts_of_factor
    {cs ds : List Condition} {C H : Expr} {n : String}
    (L : InterpretationLaws I P)
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true) (hk : ks ⊆ es)
    (hcs : ∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (ht : BranchCutsAreThin I P "x" cs F es)
    (hold : ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F es) (.app2 .mul C (.var n)) [(n,H)])
    (hlocal : ∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) (undefinedOnBranchCutsOf F ks)) →
      TermIsDefined I P (Function.update env "x" t) C ∧ TermIsDefined I P (Function.update env "x" t) H ∧
      AnalyticAt ℂ (fun v => exprValue I P (Function.update env "x" v) C) t ∧
      ContinuousAt (fun v => exprValue I P (Function.update env "x" v) H) t ∧
      ContinuousAt (fun v => exprValue I P (Function.update env "x" v) F) t) :
    BranchCutsAreThin I P "x" ds F ks ∧
    ReductionHoldsForAllExponents I P "x" ds (undefinedOnBranchCutsOf F ks) (.app2 .mul C (.var n)) [(n,H)] := by
  have hc' (env : String → ℂ) : ∀ cs : List Condition,
      (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)),
        ih fun d hd => h d (List.mem_cons_of_mem c hd)⟩
  refine ⟨branchCutsAreThin_of_subset hk (fun env h => hcs env (hc' env ds h)) ht, ?_⟩
  apply reduction_holds_across_thin_complex_cuts_of_factor L hn hcs (es := es)
  · intro env hc t hF
    have hF' := hF.mono fun _ h => (cut_domain ks).1 h |>.1
    exact (ht env hc t hF').mono fun _ h => h.mono fun _ => (cut_domain_twice hk).2
  · intro env hc t hF
    have hF' := hF.mono fun _ => (cut_domain_twice hk).1
    simpa only [evalWithPowers_undefinedOnBranchCutsOf] using hold env hc t hF'
  · intro env hc t hF
    obtain ⟨hC, hH, hCa, hHc, hFc⟩ := hlocal env hc t
      (hF.mono fun _ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2)
    refine ⟨hC, hH, hCa, hHc, ?_⟩
    simpa only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      evalWithPowers_undefinedOnBranchCutsOf] using hFc

end RetainedCuts

/-- Delete only the cut of `x`. Away from it, even the local definedness of
the coefficient and residual is obtained from the original theorem. -/
theorem reduction_holds_removing_x_cut_of_analytic_power_expressions
    {E : HeadInterpretation ℂ} {cs ds : List Condition} {F C H : Expr} {n : String} {ks : List Expr}
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hF : AnalyticPowerExpression "x" F) (hC : AnalyticPowerExpression "x" C) (hH : AnalyticPowerExpression "x" H) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
    BranchCutsAreThin I P "x" cs F (.var "x" :: ks) →
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F (.var "x" :: ks)) (.app2 .mul C (.var n)) [(n,H)] →
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ t : ℂ, t ∉ Complex.slitPlane →
      DefinedWithPowers I P (Function.update env "x" t) (undefinedOnBranchCutsOf F ks) →
      DefinedWithPowers I P (Function.update env "x" t) C ∧ DefinedWithPowers I P (Function.update env "x" t) H) →
    BranchCutsAreThin I P "x" ds F ks ∧
    ReductionHoldsForAllExponents I P "x" ds (undefinedOnBranchCutsOf F ks) (.app2 .mul C (.var n)) [(n,H)] := by
  dsimp only
  intro hcs ht hold hdom
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_retaining_complex_cuts_of_factor L hn (by simp) hcs ht hold fun env hc t hnear => ?_
  have hf := (definedWithPowers_undefinedOnBranchCutsOf_complex F ks).1 hnear.self_of_nhds |>.1
  have key : DefinedWithPowers I P (Function.update env "x" t) C ∧
      DefinedWithPowers I P (Function.update env "x" t) H := by
    by_cases hslit : t ∈ Complex.slitPlane
    · have hnF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
          (undefinedOnBranchCutsOf F (.var "x" :: ks)) := by
        filter_upwards [hnear, Complex.isOpen_slitPlane.mem_nhds hslit] with v hd hv
        obtain ⟨hf, hk⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F ks).1 hd
        refine (definedWithPowers_undefinedOnBranchCutsOf_complex F (.var "x" :: ks)).2
          ⟨hf, List.forall_mem_cons.2 ⟨⟨trivial, ?_⟩, hk⟩⟩
        simpa only [evalWithPowers, Function.update_self] using hv
      obtain ⟨hd, he⟩ := hold env (hcs env hc) t hnF
      let Φ : String → ℂ → ℂ := fun _ v => evalWithPowers I P (Function.update env "x" t) H * (v-t)
      have hΦ : HasDerivAt (Φ n) (evalWithPowers I P (Function.update env "x" t) H) t := by
        simpa [Φ] using ((hasDerivAt_id t).sub_const t).const_mul (evalWithPowers I P (Function.update env "x" t) H)
      have hG := (he Φ (by intro i hi; obtain rfl := List.mem_singleton.1 hi; exact hΦ)).1.self_of_nhds
      have hC := evalWithPowers_and_definedWithPowers_congr I P C
        (ρ := assignmentWithIntegralValues env [n] Φ "x" t) (ρ' := Function.update env "x" t) (by
          intro m hm
          have hmn := List.all_eq_true.1 hn.2 m hm
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hmn
          by_cases hx : m = "x"
          · subst m; simp [assignmentWithIntegralValues]
          · simp only [assignmentWithIntegralValues, Function.update_of_ne hx, hmn, ite_false])
      exact ⟨hC.2.1.1 hG.1, (hd (n,H) (by simp)).self_of_nhds⟩
    · exact hdom env hc t hslit hnear.self_of_nhds
  obtain ⟨hc',hh⟩ := key
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc',
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hh, ?_, ?_, ?_⟩
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hC.local_complex (E := E) env t hc').1
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hH.local_complex (E := E) env t hh).1.continuousAt
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hF.local_complex (E := E) env t hf).1.continuousAt

end OSR.Toolkit
