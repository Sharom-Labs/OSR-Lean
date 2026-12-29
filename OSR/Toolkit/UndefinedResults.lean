module

public import OSR.Calculus
public import OSR.FractionalPower.PrincipalValues.Statement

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

/-!
# Refuting a written result on a defined source neighborhood

The result-domain test is independent of the derivative calculation. For a reduction,
make each residual primitive affine with its required slope at the witness. This
allows a literal constant divisor to refute the result even when its numerator vanishes.
The domain and condition predicates are parameters, so this includes principal values.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
variable {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}

/-- The displayed closed form must have a value at every interior source point. -/
theorem not_holdsOnDomain_of_closed_form_undefined (hshape : r.shape = .antideriv)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (hG : ¬ D (Function.update env r.x t) r.result) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  exact hG (h env hc t hF).1.self_of_nhds

/-- A residual primitive with the required slope exists at the witness point.
When no choice of residual values makes the displayed result defined, the rule fails. -/
theorem not_holdsOnDomain_of_reduction_result_undefined (hshape : r.shape = .antiderivRec)
    (hlookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (hG : ∀ Φ, ¬ D (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  let slope (n : String) :=
    ((r.integrals.lookup n).map (evalWithPowers I P (Function.update env r.x t))).getD 0
  have hΦ : ∀ i ∈ r.integrals, HasDerivAt (fun v => v * slope i.1)
      (evalWithPowers I P (Function.update env r.x t) i.2) t := by
    intro i hi
    have hs : slope i.1 = evalWithPowers I P (Function.update env r.x t) i.2 := by
      simp [slope, hlookup i hi]
    rw [← hs]
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)
  exact hG _ ((h env hc t hF).2 (fun n v => v * slope n) hΦ).1.self_of_nhds

/-- A substitution cannot map an interior source point to a singularity of its
residual integrand. -/
theorem not_holdsOnDomain_of_substitution_residual_undefined (hshape : r.shape = .antiderivSubst)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (i : String × Expr) (hi : i ∈ r.integrals)
    (hG : ¬ D (Function.update env r.x
      (substitutedValueAtWithPowers I P env r.substs r.x i.1 t)) i.2) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  exact hG ((h env hc t hF).1 i hi).2.self_of_nhds

end OSR.Toolkit
