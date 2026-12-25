module

public import Mathlib.Data.String.Basic
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Substitutions with a known inverse

For `y = 1/x` or `y = x - s` the integrand can be read back from the new one, so the domain of the new integrand
near `y(t)` follows from the domain of the integrand near `t`.  The new integrand may contain any function of `y`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- **A substitution `y` with the inverse `w`**: `F(x) = c H(y) y'`, where `H(s)` has a value if `F(w(s))` has one. -/
theorem InterpretationLaws.substitutionHolds_of_inverse_function (L : InterpretationLaws I P) {x n : String} {cs : List Condition} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜, TermIsDefined I P (Function.update env x t) F →
      ∃ (y w : 𝕜 → 𝕜) (y' c : 𝕜), HasDerivAt y y' t ∧ ContinuousAt w (y t) ∧ w (y t) = t ∧
        (∀ v, exprValue I P (Function.update env x v) g = y v) ∧
        (∀ v, TermIsDefined I P (Function.update env x v) F → TermIsDefined I P (Function.update env x v) g) ∧
        (∀ s, TermIsDefined I P (Function.update env x (w s)) F → TermIsDefined I P (Function.update env x s) H) ∧
        exprValue I P (Function.update env x t) F = c * (exprValue I P (Function.update env x (y t)) H * y') ∧
        ∀ v, TermIsDefined I P (Function.update env x v) F → ∀ Φ : String → 𝕜 → 𝕜,
          TermIsDefined I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G ∧
          exprValue I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G = c * Φ n (y v)) :
    SubstitutionHoldsForAllExponents I P x cs F G [(n, H)] [(n, g)] :=
  L.substitution_holds_near_point fun env hc t hF => by
    obtain ⟨y, w, y', c, hy, hw, e, hg, hD, hH, hv, hG⟩ := h env hc t hF.self_of_nhds
    refine ⟨y, y', c, hy, hF.mono hD, hg, ?_, hv, hF.mono hG⟩
    have hw' : Tendsto w (𝓝 (y t)) (𝓝 t) := by simpa only [ContinuousAt, e] using hw
    exact (hw'.eventually hF).mono hH

end OSR.Toolkit
