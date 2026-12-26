module

public import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Integral coordinate powers with other branch cuts retained -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Keep the original body and its remaining cuts. Powers on the removed cut of `x`
are justified separately at the nonzero coordinate, rather than by a slit-plane test. -/
theorem restrictedIntegrandHasValueAndPowers_integral_coordinate
    {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {es ps : List Expr}
    {zs : List (Expr × Expr)}
    (h : ∀ env : String → ℂ, let I := FieldInterpretation.complex.withHeadInterpretation E
      let P := PowerExtension.complexWithHeads E
      AllConditionsHold I P env cs → ∀ x : ℂ,
      TermIsDefined I P (Function.update env "x" x) F →
      ∀ z ∈ zs, z.1 ∈ es ∨ (z.1 ∈ ps ∧ z.2 = .int 0) ∨
        (z.1 = .var "x" ∧ P.powDefined x (exprValue I P (Function.update env "x" x) z.2))) :
    RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) cs F
      (undefinedAtZerosOf (undefinedOnBranchCutsOf F es) ps) zs := by
  intro env hc x hF
  obtain ⟨hnear, hval, _⟩ := restrictedIntegrandHasValueAndPowers_complex E cs F es ps []
    (by simp) env hc x hF
  refine ⟨hnear, hval, fun z hz => ?_⟩
  rcases h env hc x hnear.self_of_nhds z hz with he | hp | ⟨hx, hd⟩
  · exact (restrictedIntegrandHasValueAndPowers_complex E cs F es ps [z]
      (fun w hw => by obtain rfl := List.mem_singleton.1 hw; exact .inl he)
      env hc x hF).2.2 z (by simp)
  · exact (restrictedIntegrandHasValueAndPowers_complex E cs F es ps [z]
      (fun w hw => by obtain rfl := List.mem_singleton.1 hw; exact .inr hp)
      env hc x hF).2.2 z (by simp)
  · simpa [hx, exprValue] using hd

end OSR.Toolkit
