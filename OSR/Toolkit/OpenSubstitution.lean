module

public import OSR.Toolkit.TrigSubstitution
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Substitutions at a point where the derivative of the inner function is zero

`substitutionHoldsForAllExponents_of_new_integrand_defined_near` is for a rule such as `∫ x f(x ^ 2) dx`, where `x ^ 2` maps a
neighborhood of `0` to one side of `0` only: the integral on the right has to be defined near the
image of the point.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x N : String} {cs : List Condition}
  {F H g κe : Expr}

/-- `∫ F dx = C (∫ H dy)[y = g]` with a constant `C`, if `H` is defined near `g`. -/
theorem substitutionHoldsForAllExponents_of_new_integrand_defined_near (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      DefinedWithPowers I P (Function.update env x v) F →
        (DefinedWithPowers I P (Function.update env x v) g ∧ evalWithPowers I P (Function.update env x v) g = y v) ∧
        (∀ E, AssignmentsAgreeExceptAt env E x N → E x = v → DefinedWithPowers I P E κe ∧ evalWithPowers I P E κe = C) ∧
        (∀ᶠ u in 𝓝 (y v), DefinedWithPowers I P (Function.update env x u) H) ∧
        ∃ y', HasDerivAt y y' v ∧ evalWithPowers I P (Function.update env x v) F =
          C * (evalWithPowers I P (Function.update env x (y v)) H * y')) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨C, y, h⟩ := h env hcs
  have h := hF.mono h
  obtain ⟨-, -, hH, y', hy, hFt⟩ := h.self_of_nhds
  have hat : ∀ᶠ v in 𝓝 t, substitutedValueAtWithPowers I P env [(N, g)] x N v = y v := h.mono fun v hv => by
    simpa [substitutedValueAtWithPowers] using hv.1.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨h.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv.1.1
    · rw [hat.self_of_nhds]
      exact hH
  · have hE : ∀ v, AssignmentsAgreeExceptAt env (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v) x N := fun v m h₁ h₂ => by
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, h₁, h₂]
    have hx : ∀ v, assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v x = v := fun v => by simp [assignmentWithSubstitutedIntegralValuesWithPowers]
    refine ⟨h.mono fun v hv => ⟨(hv.2.1 _ (hE v) (hx v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    rw [hat.self_of_nhds] at hΦ
    have := (hΦ.comp t hy).const_mul C
    rw [hFt]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h, hat] with v hv hv'
    have hN' : assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v N = Φ N (y v) := by
      simp only [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne hN, List.mem_singleton, ite_true, hv']
    change evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] _ Φ x v) κe * assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] _ Φ x v N = _
    rw [hN', (hv.2.1 _ (hE v) (hx v)).2]
    rfl

end OSR.FractionalPower
