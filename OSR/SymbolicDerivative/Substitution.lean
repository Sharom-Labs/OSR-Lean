module

public import OSR.Calculus
public import OSR.SymbolicDerivative.Laws
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import OSR.Rewrite
import OSR.SymbolicDerivative.Soundness

@[expose] public section

/-! # Substitution by the chain rule. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-! ## Substitution by the chain rule -/

/-- **Substitution `u = g(x)`.** A rule `∫ F dx = K · ∫ H du` with `u = g(x)` holds once, near
every point `t` where `F` is defined, `g` is differentiable in the sense of `IsDifferentiable` with
`g'(t) ≠ 0`, `g` and `H ∘ g` are defined, and `F(t) = K · H(g(t)) · g'(t)`: the strict
derivative makes `g` a local homeomorphism, which carries the definedness of `H ∘ g` near `t` to
that of `H` near `g(t)`, and the chain rule gives the derivative. -/
theorem substitutionHolds_of_chain_rule [CompleteSpace 𝕜] (C : DerivativeLaws I) {cs : List Condition} (F H g K : Expr)
    (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ IsDifferentiable C "x" (Function.update env "x" t) g ∧
      eval I (Function.update env "x" t) (derivativeExpr "x" g) ≠ 0 ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g ∧
        Defined I (Function.update env "x" (eval I (Function.update env "x" v) g)) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H *
          eval I (Function.update env "x" t) (derivativeExpr "x" g)) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] [("I1", g)] := by
  intro env hcs t hF
  obtain ⟨hK, hok, hd0, hev, heq⟩ := hobl env hcs t hF
  set gf : 𝕜 → 𝕜 := fun v => eval I (Function.update env "x" v) g with hgf
  have hs : HasStrictDerivAt gf (eval I (Function.update env "x" t) (derivativeExpr "x" g)) t :=
    hasStrictDerivAt_eval C "x" env t g hok
  have hsub : ∀ v, substitutedValueAt I env [("I1", g)] "x" "I1" v = gf v := by
    intro v; simp [substitutedValueAt, hgf]
  -- `K` does not see the bound variable nor the hole.
  have hKρ : ∀ ρ : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → ρ n = env n) →
      eval I ρ K = eval I env K ∧ (Defined I ρ K ↔ Defined I env K) := by
    intro ρ hρ
    have h' : ∀ n ∈ K.varList, ρ n = env n := fun n hn =>
      hρ n (fun h => hKx (h ▸ hn)) (fun h => hKI (h ▸ hn))
    exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨hev.mono fun v hv g' hg' => ?_, ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hg'
      exact hg' ▸ hv.1
    · rw [hsub, ← hs.map_nhds_eq hd0]
      exact hev.mono fun v hv => hv.2
  · intro Φ hΦ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    rw [hsub] at hΦ
    have hρ : ∀ v, ∀ n, n ≠ "x" → n ≠ "I1" →
        assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1)) [("I1", g)] Φ "x" v n =
          env n := by
      intro v n hx hI
      simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hI]
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [Defined, (hKρ _ (hρ v)).2, hK, true_and]
    · have hfun : (fun v => eval I (assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1))
          [("I1", g)] Φ "x" v) (.app2 .mul K (.var "I1"))) =
          fun v => eval I env K * Φ "I1" (gf v) := by
        funext v
        simp only [eval, (hKρ _ (hρ v)).1]
        simp [assignmentWithSubstitutedIntegralValues, Function.update, hsub]
      rw [hfun, heq]
      have := (hΦ.comp t hs.hasDerivAt).const_mul (eval I env K)
      convert this using 1
      · rfl
      · simp only [hgf]
        ring

/-- **Substitution `u = g(x)` by openness.** As `substitutionHolds_of_chain_rule`, but with pointwise
obligations and no condition on `g'(t)`: where `IsDifferentiable` holds, definedness is open
(`eventually_defined`), so `g` defined at `t` and `H` defined at `g(t)` are defined near them. -/
theorem substitutionHolds_of_chain_rule_pointwise [CompleteSpace 𝕜] (C : DerivativeLaws I) {cs : List Condition}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ IsDifferentiable C "x" (Function.update env "x" t) g ∧
      Defined I (Function.update env "x" t) g ∧
      IsDifferentiable C "x" (Function.update env "x" (eval I (Function.update env "x" t) g)) H ∧
      Defined I (Function.update env "x" (eval I (Function.update env "x" t) g)) H ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H *
          eval I (Function.update env "x" t) (derivativeExpr "x" g)) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] [("I1", g)] := by
  intro env hcs t hF
  obtain ⟨hK, hok, hgd, hokH, hHd, heq⟩ := hobl env hcs t hF
  set gf : 𝕜 → 𝕜 := fun v => eval I (Function.update env "x" v) g with hgf
  have hs : HasStrictDerivAt gf (eval I (Function.update env "x" t) (derivativeExpr "x" g)) t :=
    hasStrictDerivAt_eval C "x" env t g hok
  have hsub : ∀ v, substitutedValueAt I env [("I1", g)] "x" "I1" v = gf v := by
    intro v; simp [substitutedValueAt, hgf]
  have hKρ : ∀ ρ : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → ρ n = env n) →
      eval I ρ K = eval I env K ∧ (Defined I ρ K ↔ Defined I env K) := by
    intro ρ hρ
    have h' : ∀ n ∈ K.varList, ρ n = env n := fun n hn =>
      hρ n (fun h => hKx (h ▸ hn)) (fun h => hKI (h ▸ hn))
    exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨(eventually_defined C "x" env t g hok hgd).mono fun v hv g' hg' => ?_, ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hg'
      exact hg' ▸ hv
    · rw [hsub]
      exact eventually_defined C "x" env (gf t) H hokH hHd
  · intro Φ hΦ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    rw [hsub] at hΦ
    have hρ : ∀ v, ∀ n, n ≠ "x" → n ≠ "I1" →
        assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1)) [("I1", g)] Φ "x" v n =
          env n := by
      intro v n hx hI
      simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hI]
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [Defined, (hKρ _ (hρ v)).2, hK, true_and]
    · have hfun : (fun v => eval I (assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1))
          [("I1", g)] Φ "x" v) (.app2 .mul K (.var "I1"))) =
          fun v => eval I env K * Φ "I1" (gf v) := by
        funext v
        simp only [eval, (hKρ _ (hρ v)).1]
        simp [assignmentWithSubstitutedIntegralValues, Function.update, hsub]
      rw [hfun, heq]
      have := (hΦ.comp t hs.hasDerivAt).const_mul (eval I env K)
      convert this using 1
      · rfl
      · simp only [hgf]
        ring

end OSR.SymbolicDerivative
