module

public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-!
# Cuts of a base that has no value at some isolated points

`branchCutsAreThin_of_varying_bases` needs a value of each base wherever the integrand has one. The base
`a + b tan(e + f x)^2` has no value where `cos(e + f x) = 0`. These points are isolated, and
`branchCutsAreThin_of_varying_bases_away_from_isolated_zeros` only asks for the bases at the other points.

`restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero` adds an expression that is not zero where a base has a value.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `branchCutsAreThin_of_varying_bases` where the bases have values away from the zeros of `q`, which are isolated. -/
theorem branchCutsAreThin_of_varying_bases_away_from_isolated_zeros {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr} (q : (String → ℂ) → ℂ → ℂ)
    (hq : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      ∀ t : ℂ, (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) →
        ∀ᶠ v in 𝓝[≠] t, q env v ≠ 0)
    (h : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs →
      ∀ t : ℂ, q env t ≠ 0 → (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) F) → ∀ e ∈ es,
        (∀ᶠ v in 𝓝 t, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) e) ∧
        HasNonzeroDerivativeNear t fun v => exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) e) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun env hc t ht e he => ?_
  have key : ∀ᶠ t in 𝓝[≠] t, ∃ᶠ s in 𝓝 t, (∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧
      (∀ᶠ v in 𝓝 s, ContinuousAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) v) ∧
      ∃ f' ≠ 0, HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) f' s := by
    filter_upwards [hq env (L.allConditionsHold_of_conditions_with_heads hc) t (ht.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv),
      nhdsWithin_le_nhds (eventually_eventually_nhds.2 ht)] with t h0 ht
    obtain ⟨hd, f', hf⟩ := h env (L.allConditionsHold_of_conditions_with_heads hc) t h0
      (ht.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) e he
    simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hf
    have h1 : ∀ᶠ s in 𝓝[≠] t, (∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧ ∀ᶠ v in 𝓝 s,
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd),
        eventually_eventually_nhdsWithin.2 hf, self_mem_nhdsWithin] with s hds hs hst
      rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
      exact ⟨hds.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv, hs⟩
    exact (h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s hs =>
      ⟨hs.1, hs.2.mono fun _ h => h.1.continuousAt, f' s, hs.2.self_of_nhds.2,
        hs.2.self_of_nhds.1⟩
  exact frequently_frequently_nhds.1 (key.frequently.filter_mono nhdsWithin_le_nhds)

/-- `restrictedIntegrandHasValueAndPowers_complex` with one more expression `q`, which is not zero where the base `d` has a value. -/
theorem restrictedIntegrandHasValueAndPowers_complex_cons_of_ne_zero {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es : List Expr} {zs : List (Expr × Expr)}
    {d : Expr} (q : Expr) (hd : d ∈ es)
    (hq : ∀ ρ : String → ℂ, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ d →
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ q ≠ 0)
    (h : ∀ z ∈ zs, z.1 ∈ es) :
    RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) cs F (undefinedOnBranchCutsOf F es) ((q, .int 0) :: zs) := by
  intro env hc x hF
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨h1, h2, h3⟩ := restrictedIntegrandHasValueAndPowers_complex E cs F es [] zs (fun z hz => .inl (h z hz)) env hc x hF
  refine ⟨h1, h2, fun z hz => ?_⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · have := ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2 d hd
    exact .inr ⟨hq _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 this.1), 0, by simp [exprValue]⟩
  · exact h3 z hz

/-- A quadratic polynomial in the square of a tangent. -/
theorem hasNonzeroDerivativeNear_tangent_quartic {E : HeadInterpretation ℂ} {t a b c e f : ℂ} (hf : f ≠ 0) (h : b ≠ 0 ∨ c ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).tanDefined (e + f * v)) :
    HasNonzeroDerivativeNear t fun v => a + (b * (FieldInterpretation.complex.withHeadInterpretation E).tan (e + f * v) ^ 2 +
      c * ((FieldInterpretation.complex.withHeadInterpretation E).tan (e + f * v) ^ 2) ^ 2) := by
  have L := InterpretationLaws.complexWithHeads E
  have d1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).tan (e + f * v)) v :=
    hd.mono fun v hv => ((FunctionHasDerivativeAt.tan L.fn hv rfl).1.comp v
      (((hasDerivAt_id' v).const_mul f).const_add e)).differentiableAt
  have v1 := hasNonzeroDerivativeNear_quadratic (b := 0) (c := 1) (hasNonzeroDerivativeNear_tangent (E := E) (a := e) hf hd) d1 (.inr one_ne_zero)
  exact ((hasNonzeroDerivativeNear_quadratic v1 (d1.mono fun v hv => by fun_prop) h).const_add a).congr fun v => by ring

end OSR.Toolkit
