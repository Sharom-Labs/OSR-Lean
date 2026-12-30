module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section
namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
variable {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}

/-- A shared reduction requires its residuals to have values for affine primitives
with the prescribed slopes and zero values at the witness point. -/
theorem not_holdsOnDomain_of_shared_residual_undefined (hshape : r.shape = .antiderivShared)
    (hlookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body)
    (i : String × Expr) (hi : i ∈ r.integrals)
    (hG : ∀ Φ, ¬ D (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) i.2) :
    ¬ r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  let A := assignmentWithIntegralValues env (r.integrals.map Prod.fst) (fun _ _ => 0) r.x t
  let slope (n : String) := ((r.integrals.lookup n).map (evalWithPowers I P A)).getD 0
  let Φ (n : String) (v : 𝕜) := (v - t) * slope n
  have hA : assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t = A := by
    funext n
    simp [assignmentWithIntegralValues, A, Φ]
  have hΦ : ∀ j ∈ r.integrals, HasDerivAt (Φ j.1)
      (evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) j.2) t := by
    intro j hj
    rw [hA, ← show slope j.1 = evalWithPowers I P A j.2 by simp [slope, hlookup j hj]]
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const (slope j.1)
  exact hG Φ ((h env hc t hF Φ hΦ).1 i hi).self_of_nhds

end OSR.Toolkit
