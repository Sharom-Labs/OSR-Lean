module

public import OSR.Calculus

@[expose] public section
noncomputable section

/-! # A rule fails where its result is undefined. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.SourceComplex

section
open OSR OSR.Calculus Filter Topology

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_of_antiderivRec_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivRec) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.complex (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_reductionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.complex (Function.update env r.x t) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_of_antiderivSubst_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivSubst) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.complex (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (r.integrals.map Prod.fst) r.substs Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x (substitutedValueAt FieldInterpretation.complex env r.substs r.x h t)))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_substitutionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.complex (Function.update env r.x (substitutedValueAt FieldInterpretation.complex env r.substs r.x i.1 t)) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (substitutedValueAt FieldInterpretation.complex env r.substs r.x i.1 t)).mul_const (slope i.1)

end

end OSR.SourceComplex

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_real_of_antiderivRec_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivRec) (env : String → ℝ) (t : ℝ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.real env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.real (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.Holds .real := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.real (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : ℝ) := w * slope h
  apply not_reductionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.real (Function.update env r.x t) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

end

end OSR.Toolkit
