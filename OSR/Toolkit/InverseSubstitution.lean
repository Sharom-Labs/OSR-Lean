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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- **A substitution `y` with the inverse `w`**: `F(x) = c H(y) y'`, where `H(s)` has a value if `F(w(s))` has one. -/
theorem Laws.subst_inverse (L : Laws I P) {x n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env x t) F →
      ∃ (y w : 𝕜 → 𝕜) (y' c : 𝕜), HasDerivAt y y' t ∧ ContinuousAt w (y t) ∧ w (y t) = t ∧
        (∀ v, val I P (Function.update env x v) g = y v) ∧
        (∀ v, Dom I P (Function.update env x v) F → Dom I P (Function.update env x v) g) ∧
        (∀ s, Dom I P (Function.update env x (w s)) F → Dom I P (Function.update env x s) H) ∧
        val I P (Function.update env x t) F = c * (val I P (Function.update env x (y t)) H * y') ∧
        ∀ v, Dom I P (Function.update env x v) F → ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G ∧
          val I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G = c * Φ n (y v)) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, g)] :=
  L.subst_near fun env hc t hF => by
    obtain ⟨y, w, y', c, hy, hw, e, hg, hD, hH, hv, hG⟩ := h env hc t hF.self_of_nhds
    refine ⟨y, y', c, hy, hF.mono hD, hg, ?_, hv, hF.mono hG⟩
    have hw' : Tendsto w (𝓝 (y t)) (𝓝 t) := by simpa only [ContinuousAt, e] using hw
    exact (hw'.eventually hF).mono hH

end OSR.Toolkit
