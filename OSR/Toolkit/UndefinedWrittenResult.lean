module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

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

/-- The primitive is not needed to refute a reduction whose residual integrand
already has no value on the source neighborhood. -/
theorem not_holdsOnDomain_of_reduction_residual_undefined (hshape : r.shape = .antiderivRec)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (i : String × Expr) (hi : i ∈ r.integrals)
    (hG : ¬ D (Function.update env r.x t) i.2) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  exact hG ((h env hc t hF).1 i hi).self_of_nhds

/-- Failure of the coordinate itself is distinct from a singularity of the
residual at an otherwise defined substituted point. -/
theorem not_holdsOnDomain_of_substitution_auxiliary_undefined (hshape : r.shape = .antiderivSubst)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (i : String × Expr) (hi : i ∈ r.integrals) (g : Expr) (hg : r.substs.lookup i.1 = some g)
    (hG : ¬ D (Function.update env r.x t) g) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  exact hG (((h env hc t hF).1 i hi).1.self_of_nhds g hg)

end OSR.Toolkit
