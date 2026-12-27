module

public import OSR.Calculus
import OSR.Rewrite

@[expose] public section
noncomputable section

/-! # Expansion of an integral into two. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_two_integral_values_const_mul (C1 C2 t : 𝕜) :
    HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I1") C1 t ∧
      HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I2") C2 t :=
  ⟨by simpa using hasDerivAt_mul_const C1, by simpa using hasDerivAt_mul_const C2⟩

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem eval_assignmentWithIntegralValues_of_constant {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (assignmentWithIntegralValues env holes Φ "x" v) K = eval I env K ∧
      (Defined I (assignmentWithIntegralValues env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, assignmentWithIntegralValues env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [assignmentWithIntegralValues, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩

/-- **Two residual integrals** `K₁ I₁ + K₂ I₂`: the integrand is pointwise
`K₁ H₁ + K₂ H₂`. -/
theorem two_integral_expansion_holds_with_definedness {cs : List Condition} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₁) ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₂) ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1", H₁), ("osrIntegral2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hd₁, hd₂, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hd₁
    · exact hd₂
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H₁) t := hΦ ("osrIntegral1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "osrIntegral2") (eval I (Function.update env "x" t) H₂) t := hΦ ("osrIntegral2", H₂) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined,
        (eval_assignmentWithIntegralValues_of_constant hK₁.1 hK₁.2 env Φ v).2, (eval_assignmentWithIntegralValues_of_constant hK₂.1 hK₂.2 env Φ v).2,
        hk₁, hk₂, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env
          (([("osrIntegral1", H₁), ("osrIntegral2", H₂)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))) =
          fun v => eval I env K₁ * Φ "osrIntegral1" v + eval I env K₂ * Φ "osrIntegral2" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval,
          (eval_assignmentWithIntegralValues_of_constant hK₁.1 hK₁.2 env Φ v).1, (eval_assignmentWithIntegralValues_of_constant hK₂.1 hK₂.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact (hΦ₁.const_mul _).add (hΦ₂.const_mul _)

theorem two_integral_expansion_holds_of_pointwise_eq {cs : List Condition} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (h : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F = eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  apply two_integral_expansion_holds_with_definedness F H₁ H₂ K₁ K₂ hK₁ hK₂
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

end

end OSR.Toolkit
