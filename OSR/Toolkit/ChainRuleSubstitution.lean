module

public import OSR.Calculus
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics
import OSR.Rewrite
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Substitution by the chain rule, and of the reciprocal. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem substitutionHolds_of_chain_rule {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {cs : List Condition}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "osrIntegral1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] [("osrIntegral1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "osrIntegral1" := fun e => hKI (e ▸ hn)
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
    · have eqfun : (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w) (.app2 .mul K (.var "osrIntegral1"))) =
          fun w => eval I env K * Φ "osrIntegral1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt]
      change HasDerivAt (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

end

section
open OSR OSR.Calculus Filter Topology

def oneOverX : Expr := .app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem substitutionHolds_oneOverX {cs : List Condition} (F H : Expr)
    (step : ∀ (env : String → ℝ), (∀ g ∈ cs, g.Holds FieldInterpretation.real env) → ∀ w : ℝ,
      Defined FieldInterpretation.real (Function.update env "x" w) F →
      w ≠ 0 ∧ Defined FieldInterpretation.real (Function.update env "x" w⁻¹) H ∧
      eval FieldInterpretation.real (Function.update env "x" w⁻¹) H =
      eval FieldInterpretation.real (Function.update env "x" w) F * w^2) :
    SubstitutionHolds FieldInterpretation.real "x" cs F (.app2 .mul (.int (-1)) (.var "osrIntegral1"))
      [("osrIntegral1", H)] [("osrIntegral1", oneOverX)] := by
  intro env guards t source
  obtain ⟨ht, _, eqn⟩ := step env guards t source.self_of_nhds
  have invt : Tendsto (fun u : ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    have h : ContinuousAt (fun u : ℝ => u⁻¹) t⁻¹ := continuousAt_id.inv₀ (inv_ne_zero ht)
    simpa only [inv_inv] using h.tendsto
  have residual : ∀ᶠ u in 𝓝 t⁻¹, Defined FieldInterpretation.real (Function.update env "x" u) H := by
    filter_upwards [invt source] with u hu
    simpa using (step env guards u⁻¹ hu).2.1
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [source] with v hv
      simpa [oneOverX, Defined, eval, FieldInterpretation.real] using (step env guards v hv).1
    · simpa [substitutedValueAt, oneOverX, eval, FieldInterpretation.real] using residual
  · intro Φ hp
    constructor
    · filter_upwards with v
      trivial
    · have hp' := hp ("osrIntegral1", H) (by simp)
      have es : substitutedValueAt FieldInterpretation.real env [("osrIntegral1", oneOverX)] "x" "osrIntegral1" t = t⁻¹ := by
        simp [substitutedValueAt, oneOverX, eval, FieldInterpretation.real]
      change HasDerivAt (Φ "osrIntegral1")
        (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env _ "x" "osrIntegral1" t)) H)
        (substitutedValueAt FieldInterpretation.real env _ "x" "osrIntegral1" t) at hp'
      rw [es] at hp'
      have hd := (hp'.comp t ((hasDerivAt_id' t).inv ht)).neg
      convert hd using 1
      · ext v
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt, oneOverX, eval, FieldInterpretation.real]
      · change _ = -(eval FieldInterpretation.real (Function.update env "x" t⁻¹) H * (-1/t^2))
        rw [eqn]
        field_simp

end

end OSR.Toolkit
