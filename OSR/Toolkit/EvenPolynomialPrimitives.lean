module

public import OSR.FractionalPower.Toolkit
public import OSR.Heads.Polynomial
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Expand
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-! # Primitives with an even polynomial and a shifted power -/

namespace OSR.Toolkit

open OSR OSR.Heads OSR.FractionalPower Polynomial

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The nonzero-index candidate coefficients for a polynomial in `x²` of degree at most 6. -/
theorem coefficients_even_degree_le_six (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) {f g : PartialFunction 𝕜}
    (hf : IsPolynomialFunction f) (hg : ∀ v, g.dom v ∧ g.val v = f.val (v ^ 2))
    (h : I.ext.bind polynomialDegree.sym [g.val] [] = 6) :
    ∃ k0 k2 k4 k6 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [g] [0] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [2] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [2] = k2) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [4] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [4] = k4) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [6] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [6] = k6) ∧
      ∀ t, f.val (t ^ 2) = k0 + k2 * t ^ 2 + k4 * t ^ 4 + k6 * t ^ 6 := by
  obtain ⟨p, hp⟩ := hf
  have hv : ∀ v, g.val v = (expand 𝕜 2 p).eval v := fun v => by
    rw [(hg v).2, (hp _).2, expand_eval]
  have hG : IsPolynomialFunction g := ⟨_, fun v => ⟨(hg v).1, hv v⟩⟩
  have hd : (polynomialOfFunction g.val).natDegree = 6 := natDegree_eq_of_exponent_head_eq hX 6 (by simpa using h)
  have hlt : (expand 𝕜 2 p).natDegree < 7 := by rw [← polynomialOfFunction_eq hv, hd]; decide
  have hc := fun (k : 𝕜) => coefficient_head_eq_polynomial_coeff (k := k) hC hG
  simp only [polynomialOfFunction_eq hv] at hc
  refine ⟨_, _, _, _, hc 0 0 Nat.cast_zero.symm, hc 2 2 (Nat.cast_ofNat (n := 2)).symm,
    hc 4 4 (Nat.cast_ofNat (n := 4)).symm, hc 6 6 (Nat.cast_ofNat (n := 6)).symm, fun t => ?_⟩
  have h1 : (expand 𝕜 2 p).coeff 1 = 0 := by rw [coeff_expand (by decide)]; simp
  have h3 : (expand 𝕜 2 p).coeff 3 = 0 := by rw [coeff_expand (by decide)]; simp
  have h5 : (expand 𝕜 2 p).coeff 5 = 0 := by rw [coeff_expand (by decide)]; simp
  rw [← (hg t).2, hv, eval_eq_sum_range' hlt]
  simp [Finset.sum_range_succ, h1, h3, h5]

/-- Raising the exponent by one lets the derivative retain the unshifted power as a factor. -/
theorem PowerDerivativeLaws.hasDerivAt_mul_shifted_power (K : PowerDerivativeLaws I P)
    {f u : 𝕜 → 𝕜} {f' u' t p : 𝕜} (hf : HasDerivAt f f' t) (hu : HasDerivAt u u' t)
    (hp : P.powDefined (u t) p) :
    HasDerivAt (fun v => f v * P.pow (u v) (p + 1))
      ((f' * u t + f t * (p + 1) * u') * P.pow (u t) p) t := by
  refine (hf.fun_mul (K.hasDerivAt_comp (K.defined_add_one hp) hu)).congr_deriv ?_
  rw [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hp)]
  ring

end OSR.Toolkit
