module

public import OSR.Toolkit.ExpressionAbbreviations
public import OSR.Toolkit.InverseHyperbolic
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 7: linear arguments, and canceling a factor -/

namespace OSR.Rubi.Section07

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem linear_substitution_holds_complex (F H : Expr) (cs : List Condition) (hd : Condition.ne (.var "d") (.int 0) ∈ cs)
    (hchange : ∀ env : String → ℂ, env "d" ≠ 0 → ∀ v : ℂ,
      let u := env "c" + env "d" * v
      (Defined FieldInterpretation.complex (Function.update env "x" v) F →
        Defined FieldInterpretation.complex (Function.update env "x" u) H) ∧
      eval FieldInterpretation.complex (Function.update env "x" u) H = eval FieldInterpretation.complex (Function.update env "x" v) F) :
    SubstitutionHolds FieldInterpretation.complex "x" cs F oneOverDTimesIntegral [("I1", H)] [("I1", linearCPlusDTimesX)] := by
  intro env hc t hF
  have hne : env "d" ≠ 0 := by simpa [Condition.Holds, Defined, eval] using hc _ hd
  have hsub (w : ℂ) : substitutedValueAt FieldInterpretation.complex env [("I1", linearCPlusDTimesX)] "x" "I1" w =
      env "c" + env "d" * w := by simp [linearCPlusDTimesX, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp at hg
      subst g
      simp [linearCPlusDTimesX, Defined]
    · rw [hsub]
      have hinv : Tendsto (fun u : ℂ => (u - env "c") / env "d")
          (𝓝 (env "c" + env "d" * t)) (𝓝 t) := by
        have h : ContinuousAt (fun u : ℂ => (u - env "c") / env "d") (env "c" + env "d" * t) := by fun_prop
        simpa [hne] using h.tendsto
      filter_upwards [hinv.eventually hF] with u hu
      have h := (hchange env hne _).1 hu
      rw [show env "c" + env "d" * ((u - env "c") / env "d") = u by field_simp; ring] at h
      exact h
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [oneOverDTimesIntegral, Defined, eval, assignmentWithSubstitutedIntegralValues, Toolkit.complex_toInt_neg_one, hne]
    · have h := hΦ ("I1", H) (by simp)
      simp only [hsub, (hchange env hne t).2] at h
      have hg : HasDerivAt (fun w : ℂ => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      have chain := (h.comp t hg).const_mul (env "d")⁻¹
      have he : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env ([("I1", H)].map (·.1)) [("I1", linearCPlusDTimesX)] Φ "x" w) oneOverDTimesIntegral) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [oneOverDTimesIntegral, assignmentWithSubstitutedIntegralValues, hsub, eval, Toolkit.complex_toInt_neg_one]
      rw [he]
      apply chain.congr_deriv
      field_simp

theorem linear_after_shift_substitution_eq (env : String → ℂ) (hd : env "d" ≠ 0) (w : ℂ) :
    (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
  field_simp
  ring

end

end OSR.Rubi.Section07
