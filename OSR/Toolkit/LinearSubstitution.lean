module

public import OSR.Calculus
public import OSR.Rewrite
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics

@[expose] public section
noncomputable section

/-! # Substitution of a linear expression for the variable. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine substitution `c + d x`. -/
def cPlusDTimesX (c d : String) : Expr := .app2 .add (.var c) (.app2 .mul (.var d) (.var "x"))

theorem eval_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (v : 𝕜) :
    eval I (Function.update env "x" v) (cPlusDTimesX c d) = env c + env d * v := by
  simp [cPlusDTimesX, eval, Function.update, hc, hd]

theorem defined_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) (c d : String) :
    Defined I env (cPlusDTimesX c d) := by
  simp [cPlusDTimesX, Defined]

/-- The assignment induced by `x ↦ c + d x` at `w` is the update at `c + d w`. -/
theorem substitution_env_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (w : 𝕜) :
    Substitution.inducedAssignment I (Function.update env "x" w) [("x", cPlusDTimesX c d)] =
      Function.update env "x" (env c + env d * w) := by
  funext n
  by_cases hn : n = "x"
  · subst hn
    simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, eval_cPlusDTimesX I env hc hd]
  · have : ("x" = n) = False := by simp [Ne.symm hn]
    simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, Ne.symm hn, eval, Function.update, hn]

/-- **Affine substitution.** -/
theorem substitutionHolds_cPlusDTimesX {I : FieldInterpretation 𝕜} {cs : List Condition} (H : Expr) {c d : String}
    (hc : c ≠ "x") (hd : d ≠ "x") (hdI : d ≠ "I1")
    (hd0 : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → env d ≠ 0) :
    SubstitutionHolds I "x" cs (H.subst [("x", cPlusDTimesX c d)])
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))
      [("I1", H)] [("I1", cPlusDTimesX c d)] := by
  intro env hcs t hF
  have h0 := hd0 env hcs
  set U : 𝕜 → 𝕜 := fun v => env c + env d * v with hU
  have hσ := substitution_env_cPlusDTimesX I env hc hd
  -- The integrand at `w` is the residual integrand at `U w`.
  have hdefw : ∀ w, Defined I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)]) →
      Defined I (Function.update env "x" (U w)) H := by
    intro w hw
    rw [defined_substitution, hσ] at hw
    exact hw.1
  have hval : ∀ w, eval I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)]) =
      eval I (Function.update env "x" (U w)) H := by
    intro w
    rw [eval_substitution, hσ]
  have hsub : substitutedValueAt I env [("I1", cPlusDTimesX c d)] "x" "I1" t = U t := by
    simp [substitutedValueAt, eval_cPlusDTimesX I env hc hd, hU]
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨Filter.Eventually.of_forall fun w g hg => ?_, ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hg
      subst hg
      exact defined_cPlusDTimesX I _ c d
    · rw [hsub]
      -- `x = (u - c) / d` maps a neighbourhood of `U t` into one of `t`.
      have hinv : Tendsto (fun u => (u - env c) / env d) (𝓝 (U t)) (𝓝 t) := by
        have hcont : Continuous (fun u : 𝕜 => (u - env c) / env d) := by fun_prop
        have := hcont.tendsto (U t)
        rwa [show (U t - env c) / env d = t by simp [hU]; field_simp] at this
      filter_upwards [hinv.eventually hF] with u hu
      have hUu : U ((u - env c) / env d) = u := by simp [hU]; field_simp; ring
      simpa [hUu] using hdefw _ hu
  · intro Φ hΦ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    rw [hsub] at hΦ
    refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · simp [Defined, eval, assignmentWithSubstitutedIntegralValues, Function.update, hm1, h0, hd, hdI]
    · have hfun : (fun v => eval I (assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1))
          [("I1", cPlusDTimesX c d)] Φ "x" v)
          (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))) =
          fun v => (env d)⁻¹ * Φ "I1" (U v) := by
        funext v
        simp [eval, assignmentWithSubstitutedIntegralValues, substitutedValueAt, Function.update, hm1, hd, hdI, eval_cPlusDTimesX I env hc hd, hU]
      rw [hfun, hval]
      have hL : HasDerivAt U (env d) t := by
        simpa [hU] using ((hasDerivAt_id t).const_mul (env d)).const_add (env c)
      have h := (hΦ.comp t hL).const_mul (env d)⁻¹
      convert h using 1
      · funext v
        simp
      · field_simp

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {α : Type} [Field α]

theorem substitution_env_congr (I : FieldInterpretation α) (ρ : String → α) :
    ∀ σ σ' : Substitution, List.Forall₂ (fun p q => p.1 = q.1 ∧ eval I ρ p.2 = eval I ρ q.2) σ σ' →
      ∀ n, Substitution.inducedAssignment I ρ σ n = Substitution.inducedAssignment I ρ σ' n
  | [], [], _, n => rfl
  | p :: σ, q :: σ', .cons ⟨hk, hv⟩ h, n => by
    have ih := substitution_env_congr I ρ σ σ' h n
    by_cases hn : p.1 = n
    · simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, hn, ← hk, hv]
    · simpa [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, hn, ← hk] using ih

theorem substitution_apply_defined (I : FieldInterpretation α) (ρ : String → α) :
    ∀ σ : Substitution, (∀ p ∈ σ, Defined I ρ p.2) → ∀ n, Defined I ρ (σ.apply n)
  | [], _, n => by simp [Substitution.apply, Substitution.find?, Defined]
  | p :: σ, h, n => by
    by_cases hn : p.1 = n
    · simpa [Substitution.apply, Substitution.find?, hn] using h p (by simp)
    · have := substitution_apply_defined I ρ σ (fun q hq => h q (by simp [hq])) n
      simpa [Substitution.apply, Substitution.find?, hn] using this

/-- Replacing subterms by others with the same values keeps the value, and keeps definedness
when the new subterms are defined. -/
theorem defined_and_eval_subst_congr (I : FieldInterpretation α) (ρ : String → α) (K : Expr) (σ σ' : Substitution)
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ eval I ρ p.2 = eval I ρ q.2) σ σ')
    (hd : ∀ p ∈ σ', Defined I ρ p.2) :
    (Defined I ρ (K.subst σ) → Defined I ρ (K.subst σ')) ∧
      eval I ρ (K.subst σ) = eval I ρ (K.subst σ') := by
  have henv : Substitution.inducedAssignment I ρ σ = Substitution.inducedAssignment I ρ σ' := funext (substitution_env_congr I ρ σ σ' h)
  refine ⟨fun hK => ?_, by rw [eval_substitution, eval_substitution, henv]⟩
  rw [defined_substitution] at hK ⊢
  exact ⟨henv ▸ hK.1, fun n _ => substitution_apply_defined I ρ σ' hd n⟩

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Affine substitution up to identities.** -/
theorem substitutionHolds_cPlusDTimesX_of_equal_values {I : FieldInterpretation 𝕜} {cs : List Condition} (F H : Expr) {c d : String}
    (hc : c ≠ "x") (hd : d ≠ "x") (hdI : d ≠ "I1")
    (hd0 : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → env d ≠ 0)
    (hF : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ w,
      (Defined I (Function.update env "x" w) F →
        Defined I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)])) ∧
      eval I (Function.update env "x" w) F =
        eval I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)])) :
    SubstitutionHolds I "x" cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))
      [("I1", H)] [("I1", cPlusDTimesX c d)] := by
  intro env hcs t hFt
  have h := substitutionHolds_cPlusDTimesX (I := I) (cs := cs) H hc hd hdI hd0 env hcs t
    (hFt.mono fun w hw => (hF env hcs w).1 hw)
  refine ⟨h.1, fun Φ hΦ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 Φ hΦ
  exact ⟨h1, by rwa [(hF env hcs t).2]⟩

end

end OSR.Toolkit
