module

public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Substitution at a point where the new variable has the derivative 0

`InterpretationLaws.substitution_holds_allowing_zero_derivative` needs a value of the new integrand near `y(t)`, where `InterpretationLaws.substitution_holds_with_locally_constant_factor` needs `y'(t) ≠ 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `InterpretationLaws.subst_local` where `y'` may be `0` at `t`; the new integrand then needs a value near `y(t)`. -/
theorem InterpretationLaws.substitution_holds_allowing_zero_derivative {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F F' κe H g : Expr} {n : String} {cs : List Condition} (Q : (String → 𝕜) → Prop)
    (hn : n ≠ "x" ∧ (κe.varList.all fun k => decide (k ≠ n)) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ F ∧ Q ρ) (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ F)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F ∧ Q (Function.update env "x" v)) →
      ∃ C y' : 𝕜, (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) g ∧
          TermIsDefined I P (Function.update env "x" v) κe ∧ exprValue I P (Function.update env "x" v) κe = C) ∧
        HasDerivAt (fun w => exprValue I P (Function.update env "x" w) g) y' t ∧
        (∀ᶠ u in 𝓝 (exprValue I P (Function.update env "x" t) g), TermIsDefined I P (Function.update env "x" u) H) ∧
        exprValue I P (Function.update env "x" t) F =
          C * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H * y')) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul κe (.var n)) [(n, H)] [(n, g)] := by
  intro env hc t hF
  obtain ⟨C, y', h1, hy, hH, e⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => hF' _ hv)
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] "x" n v = exprValue I P (Function.update env "x" v) g := fun v => by
    simpa [substitutedValueAtWithPowers] using (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨h1.mono fun v hv g₁ hg => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using hg
      exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1
    · rw [hat]
      exact hH.mono fun u hu => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hu
  · have r : ∀ v, _ := fun v =>
      L.exprValue_congr_assignment (ρ := assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ "x" v) (ρ' := Function.update env "x" v) κe fun k hk => by
        by_cases k1 : k = "x"
        · subst k1; simp [assignmentWithSubstitutedIntegralValuesWithPowers]
        · have k2 := of_decide_eq_true (List.all_eq_true.1 hn.2 k hk)
          simp [assignmentWithSubstitutedIntegralValuesWithPowers, k1, k2]
    refine ⟨h1.mono fun v hv => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ((r v).2.2 hv.2.1), trivial⟩, ?_⟩
    have hΦ := hΦ (n, H) (by simp)
    rw [hat, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hΦ
    have := (hΦ.comp t hy).const_mul C
    rw [hv, e]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h1] with v hv
    have hN' : assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ "x" v n = Φ n (exprValue I P (Function.update env "x" v) g) := by
      simp only [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne hn.1, List.mem_singleton, ite_true, hat]
    change evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] _ Φ "x" v) κe * assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] _ Φ "x" v n = _
    rw [hN', (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (r v).1, hv.2.2]
    rfl

end OSR.Toolkit
