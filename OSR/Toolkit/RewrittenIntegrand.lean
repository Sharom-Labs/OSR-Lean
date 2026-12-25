module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section

/-! # Rules that rewrite the integrand

The result is the integral of another expression, which has the same value wherever the integrand has one. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `∫ F = ∫ H` where `H` has a value wherever `F` has one, and the same value. -/
theorem Laws.rec_rewrite (L : Laws I P) {x n : String} {cs : List Cond} {F H : Expr} (hn : n ≠ x)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env x t) F →
      Dom I P (Function.update env x t) H ∧ val I P (Function.update env x t) H = val I P (Function.update env x t) F) :
    AntiderivRecHoldsF I P x cs F (.var n) [(n, H)] :=
  L.rec_one fun env hc t hF => by
    obtain ⟨h1, h2⟩ := h env hc t hF.self_of_nhds
    refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => ?_, hasDerivAt_const _ _, hasDerivAt_const _ _, h1, fun z => trivial, ?_⟩
    · simp [val, Function.update_of_ne hn]
    · rw [h2]; ring

/-- `arctanh u` as two logarithms. -/
theorem arctanh_as_logarithms (V : InvValues I) {u v : 𝕜} (h : I.fnDefined .arctanh u) (hv : v = -u) :
    I.lnDefined (1 + u) ∧ I.lnDefined (1 + v) ∧ ∀ a b : 𝕜,
      a + b * I.ln (1 + u) * 2⁻¹ + -1 * b * I.ln (1 + v) * 2⁻¹ = a + b * I.fn .arctanh u := by
  subst hv
  obtain ⟨h1, h2, h3⟩ := V.arctanh_ln u h
  exact ⟨h1, h2, fun a b => by rw [h3]; ring⟩

/-- `(c xⁿ)⁻¹ = x⁻ⁿ/c`. -/
theorem inverse_monomial (L : Laws I P) {c n x : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (-1 * n) ∧ P.pow x (-1 * n) * c⁻¹ = (c * P.pow x n)⁻¹ := by
  have h1 := L.alg.mul_int x n (-1) h
  rw [show n * ((-1 : ℤ) : 𝕜) = -1 * n by push_cast; ring, zpow_neg_one] at h1
  exact ⟨h1.1, by rw [h1.2, mul_inv]; ring⟩

end OSR.Toolkit
