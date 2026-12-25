module

public import OSR.Calculus
import OSR.Toolkit.RubiProvenance
import OSR.SymDeriv
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! # Inverse hyperbolic functions over ℝ: definitions as logarithms, and derivatives -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem hasDerivAt_real_const_add_const_mul_sq (d e t : ℝ) :
    HasDerivAt (fun w => d + e * w ^ 2) (e * (2 * t)) t := by
  have := ((hasDerivAt_pow 2 t).const_mul e).const_add d
  simpa using this


def oneOverDTimesIntegral : Expr := .app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- Direct calculus for a recurrence with two parameter-only coefficients. -/
theorem two_integral_reduction_holds_real_of_hasDerivAt {cs : List Condition} (F E H₁ H₂ K₁ K₂ : Expr)
    (hE : ∀ h ∈ ["I1", "I2"], h ∉ E.varList)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1", "I2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      Defined FieldInterpretation.real env K₁ ∧ Defined FieldInterpretation.real env K₂ ∧
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) E ∧
        Defined FieldInterpretation.real (Function.update env "x" v) H₁ ∧
        Defined FieldInterpretation.real (Function.update env "x" v) H₂) ∧
      HasDerivAt (fun w => eval FieldInterpretation.real (Function.update env "x" w) E)
        (eval FieldInterpretation.real (Function.update env "x" t) F -
          eval FieldInterpretation.real env K₁ * eval FieldInterpretation.real (Function.update env "x" t) H₁ -
          eval FieldInterpretation.real env K₂ * eval FieldInterpretation.real (Function.update env "x" t) H₂) t) :
    ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .add E (.app2 .mul K₁ (.var "I1"))) (.app2 .mul K₂ (.var "I2")))
      [("I1", H₁), ("I2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hnear, hD⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hnear.mono fun _ h => h.2.1
    · exact hnear.mono fun _ h => h.2.2
  · have h₁ := hΦ ("I1",H₁) (by simp)
    have h₂ := hΦ ("I2",H₂) (by simp)
    refine ⟨?_, ?_⟩
    · filter_upwards [hnear] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem hE env Φ v).2,
        (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).2,
        (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).2, hv.1, hk₁, hk₂, true_and]
    · apply (((hD.add (h₁.const_mul (eval FieldInterpretation.real env K₁))).add (h₂.const_mul (eval FieldInterpretation.real env K₂))).congr_deriv
        (by ring)).congr_of_eventuallyEq
      filter_upwards with v
      simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem hE env Φ v).1,
        (eval_assignmentWithIntegralValues_const hK₁.1 hK₁.2 env Φ v).1,
        (eval_assignmentWithIntegralValues_const hK₂.1 hK₂.2 env Φ v).1]
      simp [assignmentWithIntegralValues]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem real_arccosh_eq (u : ℝ) : FieldInterpretation.real.fn .arccosh u = Real.arcosh u := rfl

theorem real_arccosh_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

theorem real_exp_eq (u : ℝ) : FieldInterpretation.real.exp u = Real.exp u := rfl

theorem real_arcsinh_eq (u : ℝ) : FieldInterpretation.real.fn .arcsinh u = Real.arsinh u := rfl

theorem three_halves_ne_intCast (k : ℤ) : (3 * 2⁻¹ : ℝ) ≠ k := by
  intro h
  have h3 : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * k)
  omega

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero {f : ℝ → ℝ} {t u : ℝ} (hf : HasDerivAt f u t) (j : ℤ)
    (h : j < 0 → f t ≠ 0) :
    HasDerivAt (fun w => (f w)^j) ((j:ℝ)*(f t)^(j-1)*u) t :=
  (hasDerivAt_zpow j _ (or_iff_not_imp_right.mpr fun hn => h (by omega))).comp t hf

theorem hasDerivAt_real_const_mul_id (f t : ℝ) : HasDerivAt (fun w => f*w) f t := by
  simpa using (hasDerivAt_id' t).const_mul f

end

end OSR.Toolkit
