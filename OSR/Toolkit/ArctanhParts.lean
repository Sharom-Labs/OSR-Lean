module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ArctanhOfFunction
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Derivatives for integration by parts with `arctanh (c x)`, `arccoth (c x)`, and logarithms of polynomials -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem hasDerivAt_const_mul_variable (c t : 𝕜) : HasDerivAt (fun v => c * v) c t := by
  simpa using (hasDerivAt_id' t).const_mul c

theorem hasDerivAt_arctanh_scale (ic : InverseFunctionDerivativeLaws I) {c t : 𝕜} (h : I.fnDefined .arctanh (c * t)) :
    ¬1 + -1 * c ^ 2 * t ^ 2 = 0 ∧ HasDerivAt (fun v => I.fn .arctanh (c * v)) (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t := by
  have e : 1 + -1 * c ^ 2 * t ^ 2 = 1 + -1 * (c * t) ^ 2 := by ring
  rw [e]
  exact ⟨one_sub_sq_ne_zero_of_arctanh_defined ic h, hasDerivAt_arctanh_comp ic (hasDerivAt_const_mul_variable c t) h⟩

theorem hasDerivAt_arccoth_scale (ic : InverseFunctionDerivativeLaws I) {c t : 𝕜} (h0 : ¬c * t = 0) (h : I.fnDefined .arctanh (c * t)⁻¹) :
    ¬1 + -1 * c ^ 2 * t ^ 2 = 0 ∧ HasDerivAt (fun v => I.fn .arctanh (c * v)⁻¹) (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t := by
  have e : 1 + -1 * c ^ 2 * t ^ 2 = 1 + -1 * (c * t) ^ 2 := by ring
  rw [e]
  exact ⟨one_sub_sq_ne_zero_of_arctanh_inv_defined ic h h0, hasDerivAt_arccoth_comp ic (hasDerivAt_const_mul_variable c t) h0 h⟩

/-- `(a + b y)^(p + 1)` and `(a + b y)^p`, for a function `y` with a derivative. -/
theorem hasDerivAt_linear_comp_pow_add_one_and_pow (L : InterpretationLaws I P) {y : 𝕜 → 𝕜} {y' a b p t : 𝕜} (hy : HasDerivAt y y' t)
    (hP : P.powDefined (a + b * y t) p) :
    P.powDefined (a + b * y t) (p + 1) ∧ P.powDefined (a + b * y t) (p + -1 * 1) ∧
      HasDerivAt (fun v => P.pow (a + b * y v) (p + 1)) ((p + 1) * P.pow (a + b * y t) p * (b * y')) t ∧
      HasDerivAt (fun v => P.pow (a + b * y v) p) (p * P.pow (a + b * y t) (p + -1 * 1) * (b * y')) t := by
  have h1 : P.powDefined (a + b * y t) (p + 1) := L.powDefined_add_one_iff.2 hP
  have hz := (hy.const_mul b).const_add a
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := L.pow.shift_defined _ _ (-1) hP
    push_cast at this
    rwa [mul_one]
  · exact (L.hasDerivAt_pow_comp (p := p + 1) hz (.inr h1)).congr_deriv (by rw [show p + 1 + -1 = p by ring])
  · exact (L.hasDerivAt_pow_comp (p := p) hz (.inr hP)).congr_deriv (by rw [mul_one])

theorem hasDerivAt_ln_affine (lc : LogDerivativeLaws I) {f g t : 𝕜} (h : I.lnDefined (f + g * t)) :
    ¬f + g * t = 0 ∧ HasDerivAt (fun v => I.ln (f + g * v)) (g * (f + g * t)⁻¹) t :=
  ⟨lc.ln_ne _ h, ((lc.ln _ h).comp t ((hasDerivAt_const_mul_variable g t).const_add f)).congr_deriv (by ring)⟩

theorem hasDerivAt_ln_quadratic_binomial (lc : LogDerivativeLaws I) {f g t : 𝕜} (h : I.lnDefined (f + g * t ^ 2)) :
    ¬f + g * t ^ 2 = 0 ∧ HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t ∧
      HasDerivAt (fun v => I.ln (f + g * v ^ 2)) (2 * g * t * (f + g * t ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t :=
    (((hasDerivAt_pow 2 t).const_mul g).const_add f).congr_deriv (by push_cast; ring)
  exact ⟨lc.ln_ne _ h, h1, ((lc.ln _ h).comp t h1).congr_deriv (by ring)⟩

/-- `x^m`, `x^(m + 1)`, and `x^(m + 2)`. -/
theorem pow_add_one_and_pow_add_two (L : InterpretationLaws I P) {t m : 𝕜} (hx : P.powDefined t m) :
    P.powDefined t (m + 1) ∧ P.powDefined t (m + 2) ∧ P.pow t (m + 1) = P.pow t m * t ∧
      P.pow t (m + 2) = P.pow t m * t ^ 2 ∧ HasDerivAt (fun v => P.pow v (m + 1)) ((m + 1) * P.pow t m) t := by
  have h1 : P.powDefined t (m + 1) := L.powDefined_add_one_iff.2 hx
  have h2 : P.powDefined t (m + 2) := by
    have := L.powDefined_add_one_iff.2 h1
    rwa [show m + 1 + 1 = m + 2 by ring] at this
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hx
  refine ⟨h1, h2, L.pow_add_one t0, ?_, ?_⟩
  · rw [show m + 2 = m + 1 + 1 by ring, L.pow_add_one t0, L.pow_add_one t0]
    ring
  · exact (L.hasDerivAt_pow_comp (p := m + 1) (hasDerivAt_id' t) (.inr h1)).congr_deriv (by
      rw [show m + 1 + -1 = m by ring, mul_one])

end OSR.Toolkit
