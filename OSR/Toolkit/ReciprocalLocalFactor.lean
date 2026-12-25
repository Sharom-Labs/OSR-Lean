module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowerWeight

@[expose] public section

/-! # The substitution `y = 1/x` with a factor that is constant only near each point -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `∫ F dx = κ(x) (∫ H dy)[y = 1/x]` for `F(x) = -κ(x) H(1/x)/x²` and a factor `κ` with the derivative `0`. -/
theorem InterpretationLaws.substitution_reciprocal_near (L : InterpretationLaws I P) {x n : String} {cs : List Condition} {F H κe : Expr} (hn : n ≠ x)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∃ κ : 𝕜 → 𝕜, ∀ t : 𝕜, TermIsDefined I P (Function.update env x t) F →
      t ≠ 0 ∧ TermIsDefined I P (Function.update env x t⁻¹) H ∧ HasDerivAt κ 0 t ∧
        exprValue I P (Function.update env x t) F = -κ t * (exprValue I P (Function.update env x t⁻¹) H * (t ^ 2)⁻¹) ∧
        ∀ z : 𝕜, TermIsDefined I P (Function.update (Function.update env n z) x t) κe ∧
          exprValue I P (Function.update (Function.update env n z) x t) κe = κ t) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var n)) [(n, H)]
      [(n, .app2 .mul (.int 1) (.pow (.var x) (.int (-1))))] := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero hn fun env hc => ?_
  obtain ⟨κ, h⟩ := h env (L.allConditionsHold_of_conditions hc)
  refine ⟨κ, fun v => v⁻¹, fun v hF => ?_⟩
  obtain ⟨v0, h1, h2, h3, h4⟩ := h v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF)
  refine ⟨h2, ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined, exprValue, v0]), (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (by simp [exprValue])⟩, fun E hE hx => ?_,
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h1, -(v ^ 2)⁻¹, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0)), ?_⟩
  · have e : E = Function.update (Function.update env n (E n)) x v := by
      funext k
      by_cases hk : k = x
      · subst hk; simp [hx]
      · by_cases hk' : k = n
        · subst hk'; simp [hk]
        · simp [hk, hk', hE k hk hk']
    rw [e]
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h4 _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (h4 _).2⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h3]
    ring

end OSR.Toolkit
