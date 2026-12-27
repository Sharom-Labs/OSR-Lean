module

public import OSR.SymbolicDerivative.TwoIntegrals -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! # Reductions with one integral, and expansions of a linear factor. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- Recover the recursive rule from a direct derivative for its explicit summand. -/
theorem reduction_holds_real_of_hasDerivAt {cs : List Condition} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      Defined FieldInterpretation.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) E ∧
        Defined FieldInterpretation.real (Function.update env "x" v) H) ∧
      HasDerivAt (fun w => eval FieldInterpretation.real (Function.update env "x" w) E)
        (eval FieldInterpretation.real (Function.update env "x" t) F -
          eval FieldInterpretation.real env K * eval FieldInterpretation.real (Function.update env "x" t) H) t) :
    ReductionHolds FieldInterpretation.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, hd, hD⟩ := hobl env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd.mono fun _ h => h.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).2,
        (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).2, hK, hv.1, true_and]
    · have hfun : (fun v => eval FieldInterpretation.real (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval FieldInterpretation.real (Function.update env "x" v) E + eval FieldInterpretation.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).1,
          (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun]
      exact (hD.add (hΦ.const_mul _)).congr_deriv (by ring)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

abbrev aTimesFirstPlusBTimesSecondIntegral := sumExpression (productExpression (.var "a") (.var "I1")) (productExpression (.var "b") (.var "I2"))

theorem reductionHolds_of_eval_eq_linear_combination (I : FieldInterpretation K) (F H J : Expr)
    (point : ∀ env : String → K, Defined I env F → Defined I env H ∧ Defined I env J ∧
      eval I env F = env "a" * eval I env H + env "b" * eval I env J) :
    ReductionHolds I "x" [] F aTimesFirstPlusBTimesSecondIntegral [("I1",H),("I2",J)] := by
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => (point _ h).1
    · exact source.mono fun _ h => (point _ h).2.1
  · exact Eventually.of_forall fun _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  · have s := slopes ("I1",H) (by simp)
    have u := slopes ("I2",J) (by simp)
    rw [(point _ source.self_of_nhds).2.2]
    simp [eval,assignmentWithIntegralValues]
    exact (s.const_mul (env "a")).add (u.const_mul (env "b"))

theorem mul_linear_expansion_holds (I : FieldInterpretation K) (W U : Expr) :
    ReductionHolds I "x" [] (productExpression W (aPlusBTimesExpression U)) aTimesFirstPlusBTimesSecondIntegral [("I1",W),("I2",productExpression W U)] := by
  apply reductionHolds_of_eval_eq_linear_combination
  intro env h
  refine ⟨h.1, ⟨h.1,h.2.2.2⟩,?_⟩
  simp only [eval]
  ring

theorem mul_linear_mul_expansion_holds (I : FieldInterpretation K) (W U D : Expr) :
    ReductionHolds I "x" [] (productExpression (productExpression W (aPlusBTimesExpression U)) D) aTimesFirstPlusBTimesSecondIntegral
      [("I1",productExpression W D),("I2",productExpression (productExpression W U) D)] := by
  apply reductionHolds_of_eval_eq_linear_combination
  intro env h
  refine ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.1,h.1.2.2.2⟩,h.2⟩,?_⟩
  simp only [eval]
  ring

end

section
open OSR OSR.Calculus Filter Topology

theorem holds_of_pointwise_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    {F H : Expr} {cs : List Condition}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    ReductionHolds I "x" cs F (.var "osrIntegral1") [("osrIntegral1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, assignmentWithIntegralValues] using slopes ("osrIntegral1", H) (by simp)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
theorem reductionHolds_const_mul_integral {cs : List Condition} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["osrIntegral1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H) t := hΦ ("osrIntegral1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("osrIntegral1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "osrIntegral1"))) = fun v => eval I env K * Φ "osrIntegral1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact hΦ₁.const_mul _

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem reduction_holds_of_constant_right_factor (C : DerivativeLaws I) (cs : List Condition) (H T K : Expr)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (ok : ∀ env, Defined I env H → IsDifferentiable C "x" env H)
    (constant : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      (Defined I (Function.update env "x" t) T → Defined I env K) ∧
      eval I (Function.update env "x" t) T = eval I env K) :
    ReductionHolds I "x" cs (.app2 .mul H T) (.app2 .mul K (.var "I1")) [("I1", H)] := by
  refine scaled_rewriting_holds_of_pointwise_eq C _ H K hk ?_
  intro env hcs t hF
  have h := hF.self_of_nhds
  rw [Defined] at h
  obtain ⟨hd, he⟩ := constant env hcs t
  exact ⟨hd h.2, ok _ h.1, h.1, by rw [eval, he, mul_comm]⟩

end

end OSR.Toolkit
