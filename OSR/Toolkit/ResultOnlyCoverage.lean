module

public import OSR.Toolkit.VariantCoverage

@[expose] public section

namespace OSR.Calculus

/-- A real rule with no exclusions keeps its whole source domain when only its result changes. -/
theorem CalculusRule.covered_by_result_replacement_real {r : CalculusRule} {heads : List HeadSemantics}
    (id : String) (result : Expr) (hcut : r.offCutReal = []) (hex : r.excluded = [])
    (hs : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ), E.Admits HeadSemantics.real heads ∧
      (CoverageReading.real E).SourceAt r env t) :
    r.CoveredByVariants heads [{ r with id, result }] .real := by
  refine ⟨by simp, ?_, hs, ?_⟩
  · simp
  · intro E _ env t h
    refine ⟨{ r with id, result }, List.mem_cons_self, ?_⟩
    simpa [CoverageReading.AppliesAt, CoverageReading.SourceAt, CoverageReading.real, hcut, hex, undefinedAtZerosOf, undefinedOnBranchCutsOf] using h

end OSR.Calculus
