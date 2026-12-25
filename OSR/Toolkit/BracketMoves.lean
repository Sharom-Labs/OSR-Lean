module

public import OSR.FractionalPower.Semantics

@[expose] public section

/-!
# Rules that only move brackets

Some of Rubi's rules return the integral of the same integrand: they write `F[c x + d]` for
`F[v]` with a linear `v`, or `a (b c)` for `(a b) c`.  Their statements say that the integral of the
rewritten integrand is an antiderivative of the integrand.  This holds in every interpretation.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `∫ F = ∫ H` if `H` is defined where `F` is, with the same value. -/
theorem same_integral {cs : List Condition} {F H : Expr} {n : String} (hn : n ≠ "x")
    (h : ∀ env : String → 𝕜, DefinedWithPowers I P env F →
      DefinedWithPowers I P env H ∧ evalWithPowers I P env H = evalWithPowers I P env F) :
    ReductionHoldsForAllExponents I P "x" cs F (.var n) [(n, H)] := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · rw [List.mem_singleton.1 hi]
    exact hF.mono fun v hv => (h _ hv).1
  · have hd := hΦ _ (List.mem_singleton.2 rfl)
    rw [(h _ hF.self_of_nhds).2] at hd
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers], ?_⟩
    simpa [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn] using hd

/-- `∫ (A B) C = ∫ A (B C)`. -/
theorem mul_assoc_integral {cs : List Condition} {A B C : Expr} {n : String} (hn : n ≠ "x") :
    ReductionHoldsForAllExponents I P "x" cs (.app2 .mul (.app2 .mul A B) C) (.var n)
      [(n, .app2 .mul A (.app2 .mul B C))] :=
  same_integral hn fun env h => by
    simp only [DefinedWithPowers, evalWithPowers] at h ⊢
    exact ⟨by tauto, (mul_assoc _ _ _).symm⟩

end OSR.Toolkit
