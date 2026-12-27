module

public import OSR.Calculus
import Mathlib.Data.String.Basic
import OSR.Rewrite

@[expose] public section
noncomputable section

/-! # Substitution with a constant factor, or a factor that is constant nearby. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem substitution_holds_with_constant_factor {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {cs : List Condition}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] [("I1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "I1" := fun e => hKI (e ▸ hn)
    simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substitutedValueAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substitutedValueAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1",g)] Φ "x" w) (.app2 .mul K (.var "I1"))) =
          fun w => eval I env K * Φ "I1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt]
      change HasDerivAt (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A parameter ratio may depend on x in the syntax, but become constant on the input domain. -/
theorem substitution_holds_real_of_local_scale {cs : List Condition} (F H g K : Expr) (hKI : "I1" ∉ K.varList)
    (obligation : ∀ env : String → ℝ, (∀ c ∈ cs, c.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      let gf := fun w => eval FieldInterpretation.real (Function.update env "x" w) g
      ∃ k slope : ℝ,
        (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) K ∧
          eval FieldInterpretation.real (Function.update env "x" w) K = k ∧
          Defined FieldInterpretation.real (Function.update env "x" w) g) ∧
        (∀ᶠ y in 𝓝 (gf t), Defined FieldInterpretation.real (Function.update env "x" y) H) ∧
        HasDerivAt gf slope t ∧
        eval FieldInterpretation.real (Function.update env "x" t) F =
          k * eval FieldInterpretation.real (Function.update env "x" (gf t)) H * slope) :
    SubstitutionHolds FieldInterpretation.real "x" cs F (.app2 .mul K (.var "I1"))
      [("I1",H)] [("I1",g)] := by
  intro env hc t hF
  obtain ⟨k, slope, hK, hH, hd, heq⟩ := obligation env hc t hF
  let gf := fun v => eval FieldInterpretation.real (Function.update env "x" v) g
  have hsub (v : ℝ) : substitutedValueAt FieldInterpretation.real env [("I1",g)] "x" "I1" v = gf v := by
    simp [substitutedValueAt, gf]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hK] with w hw
      intro r hr
      simp at hr
      exact hr ▸ hw.2.2
    · simpa only [hsub] using hH
  · intro Φ hΦ
    have hI := hΦ ("I1",H) (by simp)
    simp only [hsub] at hI
    have hKenv (v : ℝ) :
        eval FieldInterpretation.real (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v) K =
          eval FieldInterpretation.real (Function.update env "x" v) K ∧
        (Defined FieldInterpretation.real (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v) K ↔
          Defined FieldInterpretation.real (Function.update env "x" v) K) := by
      have hρ (s : String) (hs : s ∈ K.varList) :
          assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v s = Function.update env "x" v s := by
        have hn : s ≠ "I1" := by intro hh; exact hKI (hh ▸ hs)
        by_cases hx : s = "x" <;> simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hn]
      exact ⟨Calculus.eval_congr _ _ hρ, Calculus.defined_congr _ _ hρ⟩
    constructor
    · filter_upwards [hK] with v hv
      simpa only [List.map_cons, List.map_nil, Defined, (hKenv v).2, and_true] using hv.1
    · rw [heq]
      apply (((hI.comp t hd).const_mul k).congr_deriv (by ring)).congr_of_eventuallyEq
      filter_upwards [hK] with v hv
      simp only [List.map_cons,List.map_nil,eval,(hKenv v).1,hv.2.1]
      simp [gf, assignmentWithSubstitutedIntegralValues, hsub]

end

end OSR.Toolkit
