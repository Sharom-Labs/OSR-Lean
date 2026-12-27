module

public import OSR.SymbolicDerivative.IntegralValues -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.SymbolicDerivative.Soundness -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # Reductions with two residual integrals, and rewritings with a constant factor. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-! ## Several residual integrals -/

/-- **Explicit term plus two residual integrals** `E + K₁ I₁ + K₂ I₂`, from pointwise
obligations at `t`. -/
theorem two_integral_reduction_holds_on_open (C : DerivativeLaws I) {cs : List Condition} (F E H₁ H₂ K₁ K₂ : Expr)
    (hE : ∀ h ∈ ["I1", "I2"], h ∉ E.varList)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧ IsDifferentiable C "x" (Function.update env "x" t) E ∧
      Defined I (Function.update env "x" t) E ∧ IsDifferentiable C "x" (Function.update env "x" t) H₁ ∧
      Defined I (Function.update env "x" t) H₁ ∧ IsDifferentiable C "x" (Function.update env "x" t) H₂ ∧
      Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I (Function.update env "x" t) (derivativeExpr "x" E) +
          eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2")))
      [("I1", H₁), ("I2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hokE, hdE, hok₁, hd₁, hok₂, hd₂, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact eventually_defined C "x" env t H₁ hok₁ hd₁
    · exact eventually_defined C "x" env t H₂ hok₂ hd₂
  · have hΦ₁ : HasDerivAt (Φ "I1") (eval I (Function.update env "x" t) H₁) t := hΦ ("I1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "I2") (eval I (Function.update env "x" t) H₂) t := hΦ ("I2", H₂) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_defined C "x" env t E hokE hdE] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem hE env Φ v).2,
        (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).2, (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).2,
        hk₁, hk₂, hv, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env
          (([("I1", H₁), ("I2", H₂)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2")))) =
          fun v => eval I (Function.update env "x" v) E + eval I env K₁ * Φ "I1" v +
            eval I env K₂ * Φ "I2" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem hE env Φ v).1,
          (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).1, (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact ((hasStrictDerivAt_eval C "x" env t E hokE).hasDerivAt.add
        (hΦ₁.const_mul _)).add (hΦ₂.const_mul _)

/-- **Two residual integrals** `K₁ I₁ + K₂ I₂`: the integrand is pointwise
`K₁ H₁ + K₂ H₂`. -/
theorem two_integral_expansion_holds_of_pointwise_eq (C : DerivativeLaws I) {cs : List Condition} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧ IsDifferentiable C "x" (Function.update env "x" t) H₁ ∧
      Defined I (Function.update env "x" t) H₁ ∧ IsDifferentiable C "x" (Function.update env "x" t) H₂ ∧
      Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1", H₁), ("I2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hok₁, hd₁, hok₂, hd₂, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact eventually_defined C "x" env t H₁ hok₁ hd₁
    · exact eventually_defined C "x" env t H₂ hok₂ hd₂
  · have hΦ₁ : HasDerivAt (Φ "I1") (eval I (Function.update env "x" t) H₁) t := hΦ ("I1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "I2") (eval I (Function.update env "x" t) H₂) t := hΦ ("I2", H₂) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined,
        (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).2, (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).2,
        hk₁, hk₂, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env
          (([("I1", H₁), ("I2", H₂)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))) =
          fun v => eval I env K₁ * Φ "I1" v + eval I env K₂ * Φ "I2" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval,
          (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).1, (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact (hΦ₁.const_mul _).add (hΦ₂.const_mul _)

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
theorem scaled_rewriting_holds_of_pointwise_eq (C : DerivativeLaws I) {cs : List Condition} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧ IsDifferentiable C "x" (Function.update env "x" t) H ∧
      Defined I (Function.update env "x" t) H ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hok, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact eventually_defined C "x" env t H hok hd
  · have hΦ₁ : HasDerivAt (Φ "I1") (eval I (Function.update env "x" t) H) t := hΦ ("I1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "I1"))) = fun v => eval I env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact hΦ₁.const_mul _

end OSR.SymbolicDerivative
