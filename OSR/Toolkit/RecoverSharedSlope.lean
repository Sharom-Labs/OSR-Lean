module

public import OSR.FractionalPower.Semantics

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- In an integration by parts with free constants of integration, the derivative of the shared
factor is forced by the derivative of the written result. The first primitive can have value one
at the point, so neither a zero weight nor cancellation between the other primitives hides a
missing derivative or an incorrect slope. -/
theorem hasDerivAt_shared_factor_of_unit_primitive {K : Type} [NontriviallyNormedField K]
    {A Φ T : K → K} {t w j : K}
    (hΦ : HasDerivAt Φ w t) (unit : Φ t = 1) (hT : HasDerivAt T j t)
    (hR : HasDerivAt (fun x => A x * Φ x - T x) (A t * w) t) : HasDerivAt A j t := by
  have nz : Φ t ≠ 0 := by simp [unit]
  have hmul : HasDerivAt (fun x => A x * Φ x) (A t * w + j) t :=
    (hR.fun_add hT).congr_of_eventuallyEq (.of_forall fun x => (sub_add_cancel _ _).symm)
  have hd := hmul.fun_div hΦ nz
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hΦ.continuousAt.eventually_ne nz] with x hx
    exact (mul_div_cancel_right₀ (A x) hx).symm
  · simp [unit]

/-- For a shared reduction, the constants of integration can be chosen independently of the
required derivative values at a single point. In particular the first primitive can be one there. -/
theorem exists_shared_affine_primitives {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} {r : CalculusRule}
    (hlookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (env : String → K) (t : K) (initial : String → K) :
    ∃ Φ : String → K → K, (∀ n, Φ n t = initial n) ∧
      ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
        (evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) i.2) t := by
  let A := assignmentWithIntegralValues env (r.integrals.map Prod.fst) (fun n _ => initial n) r.x t
  let slope (n : String) := ((r.integrals.lookup n).map (evalWithPowers I P A)).getD 0
  let Φ (n : String) (v : K) := (v - t) * slope n + initial n
  have hΦ (n : String) : Φ n t = initial n := by simp [Φ]
  have hA : assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t = A := by
    funext n
    simp [assignmentWithIntegralValues, A, hΦ]
  refine ⟨Φ, hΦ, fun j hj => ?_⟩
  rw [hA, ← show slope j.1 = evalWithPowers I P A j.2 by simp [slope, hlookup j hj]]
  simpa only [one_mul] using (((hasDerivAt_id' t).sub_const t).mul_const (slope j.1)).add_const (initial j.1)

end OSR.Toolkit
