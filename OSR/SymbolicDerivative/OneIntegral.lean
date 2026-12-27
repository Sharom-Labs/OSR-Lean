module

public import OSR.Rewrite -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.SymbolicDerivative.IntegralValues -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.SymbolicDerivative.Soundness -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # Antiderivatives, and explicit terms plus one residual integral. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-! ## Explicit terms plus a residual integral -/

/-- **Explicit term plus `K` times a residual integral**, from pointwise obligations at `t`. -/
theorem reductionHolds_of_derivative_add_mul_pointwise (C : DerivativeLaws I) {cs : List Condition} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ IsDifferentiable C "x" (Function.update env "x" t) E ∧
      Defined I (Function.update env "x" t) E ∧ IsDifferentiable C "x" (Function.update env "x" t) H ∧
      Defined I (Function.update env "x" t) H ∧
      eval I (Function.update env "x" t) F =
        eval I (Function.update env "x" t) (derivativeExpr "x" E) +
          eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, hokE, hdE, hokH, hdH, heq⟩ := hobl env hcs t hF
  have hKρ : ∀ v Φ, eval I (assignmentWithIntegralValues env ["I1"] Φ "x" v) K = eval I env K ∧
      (Defined I (assignmentWithIntegralValues env ["I1"] Φ "x" v) K ↔ Defined I env K) := by
    intro v Φ
    have h' : ∀ n ∈ K.varList, assignmentWithIntegralValues env ["I1"] Φ "x" v n = env n := by
      intro n hn
      have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
      have hI : n ≠ "I1" := fun h => hKI (h ▸ hn)
      simp [assignmentWithIntegralValues, Function.update, hx, hI]
    exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact eventually_defined C "x" env t H hokH hdH
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined C "x" env t E hokE hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).2,
        (hKρ v Φ).2, hK, hv, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval I (Function.update env "x" v) E + eval I env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).1,
          (hKρ v Φ).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact (hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt.add (hΦ.const_mul _)

/-- **Explicit term plus a residual integral** (coefficient one). -/
theorem one_integral_reduction_holds_on_open (C : DerivativeLaws I) {cs : List Condition} (F E H : Expr)
    (hEI : "I1" ∉ E.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      IsDifferentiable C "x" (Function.update env "x" t) E ∧
      Defined I (Function.update env "x" t) E ∧ IsDifferentiable C "x" (Function.update env "x" t) H ∧
      Defined I (Function.update env "x" t) H ∧
      eval I (Function.update env "x" t) F =
        eval I (Function.update env "x" t) (derivativeExpr "x" E) + eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .add E (.var "I1")) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hokE, hdE, hokH, hdH, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact eventually_defined C "x" env t H hokH hdH
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined C "x" env t E hokE hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).2, hv,
        true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.var "I1"))) =
          fun v => eval I (Function.update env "x" v) E + Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact (hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt.add hΦ

/-- **Closed-form antiderivative** from pointwise obligations at `t`. -/
theorem antiderivative_holds_of_symbolic_derivative_on_open (C : DerivativeLaws I) {cs : List Condition} (F E : Expr)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      IsDifferentiable C "x" (Function.update env "x" t) E ∧ Defined I (Function.update env "x" t) E ∧
      eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) (derivativeExpr "x" E)) :
    AntiderivativeHoldsUnderConditions I "x" cs F E := by
  intro env hcs t hF
  obtain ⟨hokE, hdE, heq⟩ := hobl env hcs t hF
  refine ⟨eventually_defined C "x" env t E hokE hdE, ?_⟩
  rw [heq]
  exact (hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt

end OSR.SymbolicDerivative
