module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

/-! # Coverage of a written integral by proved variants

Coverage starts with the written tests and the local domain of the source, not
with the strengthened tests or a branch cut in a proof. A replacement result
may repair a singularity of the written result; that singularity is not an
excuse to omit an otherwise defined source point. Each selected variant must
be usable on a neighborhood of the very same point, not merely nearby. The
individual antiderivative theorems supply their own result and residual
definedness there. Coverage is separate from, and never substitutes for,
those theorems.
-/

namespace OSR.Calculus

open OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A reading of expressions, conditions, and proof-domain cuts. -/
structure CoverageReading (𝕜 : Type) [NontriviallyNormedField 𝕜] where
  defined : CalculusRule → (String → 𝕜) → Expr → Prop
  condition : (String → 𝕜) → Condition → Prop
  cuts : CalculusRule → List Expr

/-- The tests of the source hold and its integrand has a value locally. -/
def CoverageReading.SourceAt (S : CoverageReading 𝕜) (r : CalculusRule)
    (env : String → 𝕜) (t : 𝕜) : Prop :=
  (∀ c ∈ r.conditions, S.condition env c) ∧
    ∀ᶠ v in 𝓝 t, S.defined r (Function.update env r.x v) r.body

/-- This is the source premise of the variant's antiderivative theorem. -/
def CoverageReading.AppliesAt (S : CoverageReading 𝕜) (r : CalculusRule)
    (env : String → 𝕜) (t : 𝕜) : Prop :=
  (∀ c ∈ r.conditions, S.condition env c) ∧
    ∀ᶠ v in 𝓝 t, S.defined r (Function.update env r.x v)
      (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (S.cuts r)) r.excluded)

/-- Every written source point is covered by at least one of the named cases. -/
def CoverageReading.CoversAt (S : CoverageReading 𝕜) (r : CalculusRule)
    (cases : List CalculusRule) : Prop :=
  ∀ env t, S.SourceAt r env t → ∃ v ∈ cases, S.AppliesAt v env t

/-- Both branches use the same source premise. A cut or extra guard in either
branch still has to be discharged by that branch. -/
theorem CoverageReading.coversAt_of_eq_or_ne {S : CoverageReading 𝕜}
    {r zero nonzero : CalculusRule} (u : (String → 𝕜) → 𝕜)
    (hz : ∀ env t, S.SourceAt r env t → u env = 0 → S.AppliesAt zero env t)
    (hn : ∀ env t, S.SourceAt r env t → u env ≠ 0 → S.AppliesAt nonzero env t) :
    S.CoversAt r [zero, nonzero] :=
  fun env t ht => (eq_or_ne (u env) 0).elim
    (fun h => ⟨zero, List.mem_cons_self, hz env t ht h⟩)
    (fun h => ⟨nonzero, List.mem_cons_of_mem _ (List.mem_cons_self ..), hn env t ht h⟩)

/-- Read the source and proof domain as in the real antiderivative theorem. -/
def CoverageReading.real (E : HeadInterpretation ℝ) : CoverageReading ℝ where
  defined _ := DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
  condition := ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
  cuts := CalculusRule.offCutReal

/-- Read the source and proof domain with principal values of constants.
Over ℂ, coverage concerns points off the principal cuts of radicands and
arguments that vary with `x`, as in the antiderivative statements. It does
not assert coverage at all complex `x`. -/
def CoverageReading.complex (E : HeadInterpretation ℂ) : CoverageReading ℂ where
  defined r := HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) .complex r.varyingVariables
  condition := ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) .complex
  cuts := CalculusRule.offCutComplex

/-- Cases must be integrations of the same written integrand and must cover
its source domain for every interpretation of its heads. An inhabited source
domain prevents a vacuous certificate. -/
def CalculusRule.CoveredByVariants (r : CalculusRule) (heads : List HeadSemantics)
    (cases : List CalculusRule) (d : Domain) : Prop :=
  cases ≠ [] ∧
    (∀ v ∈ cases, v.x = r.x ∧ v.body = r.body ∧ v.independent = r.independent) ∧
    match d with
    | .real =>
      (∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ), E.Admits HeadSemantics.real heads ∧
        (CoverageReading.real E).SourceAt r env t) ∧
      ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real heads → (CoverageReading.real E).CoversAt r cases
    | .complex =>
      (∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ), E.Admits HeadSemantics.complex heads ∧
        (CoverageReading.complex E).SourceAt r env t) ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex heads → (CoverageReading.complex E).CoversAt r cases
    | .boolean => False

end OSR.Calculus
