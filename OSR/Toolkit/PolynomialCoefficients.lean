module

public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# Polynomials of bounded degree in a rule

The coefficients that `Coeff` reads, and the polynomial written with them.
-/

namespace OSR.Toolkit

open OSR OSR.Heads OSR.FractionalPower Polynomial

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {f : PartialFunction 𝕜}

/-- A polynomial of degree at most 2, with its coefficients. -/
theorem coefficients_two (L : PolynomialLawsNearPoint I P) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hf : IsPolynomialFunction f)
    (h : I.lt (I.ext.bind polynomialDegree.sym [f.val] []) 2 ∨ 2 = I.ext.bind polynomialDegree.sym [f.val] []) :
    ∃ k0 k1 k2 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [f] [0] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [1] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [1] = k1) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [2] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [2] = k2) ∧
      ∀ t, f.val t = k0 + k1 * t + k2 * t ^ 2 :=
  ⟨_, _, _, ⟨(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).1, rfl⟩,
    ⟨(coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).1, rfl⟩,
    ⟨(coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1, rfl⟩,
    eval_eq_coefficients_of_natDegree_lt_three hC hf (natDegree_lt_succ_of_exponent_head_le L hX 2 (by simpa using h))⟩

/-- A polynomial of degree at most 3, with its coefficients. -/
theorem polynomial_coefficients_of_degree_le_three (L : PolynomialLawsNearPoint I P) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hf : IsPolynomialFunction f)
    (h : I.lt (I.ext.bind polynomialDegree.sym [f.val] []) 3 ∨ 3 = I.ext.bind polynomialDegree.sym [f.val] []) :
    ∃ k0 k1 k2 k3 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [f] [0] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [1] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [1] = k1) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [2] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [2] = k2) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [3] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [3] = k3) ∧
      ∀ t, f.val t = k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 :=
  ⟨_, _, _, _, ⟨(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).1, rfl⟩,
    ⟨(coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).1, rfl⟩,
    ⟨(coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1, rfl⟩,
    ⟨(coefficient_head_eq_polynomial_coeff hC hf 3 (Nat.cast_ofNat (n := 3)).symm).1, rfl⟩,
    eval_eq_coefficients_of_natDegree_lt_four hC hf (natDegree_lt_succ_of_exponent_head_le L hX 3 (by simpa using h))⟩

/-- A polynomial in `x²` of degree at most 4, with its coefficients. -/
theorem coefficients_even (L : PolynomialLawsNearPoint I P) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hf : IsPolynomialFunction f) {g : PartialFunction 𝕜}
    (hg : ∀ v, g.dom v ∧ g.val v = f.val (v ^ 2))
    (h : I.lt (I.ext.bind polynomialDegree.sym [g.val] []) 4 ∨ 4 = I.ext.bind polynomialDegree.sym [g.val] []) :
    ∃ k0 k2 k4 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [g] [0] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [2] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [2] = k2) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [4] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [4] = k4) ∧
      ∀ t, f.val (t ^ 2) = k0 + k2 * t ^ 2 + k4 * t ^ 4 := by
  obtain ⟨p, hp⟩ := hf
  have hv : ∀ v, g.val v = (expand 𝕜 2 p).eval v := fun v => by
    rw [(hg v).2, (hp _).2, expand_eval]
  have hG : IsPolynomialFunction g := ⟨_, fun v => ⟨(hg v).1, hv v⟩⟩
  have hd := natDegree_lt_succ_of_exponent_head_le L hX 4 (by simpa using h)
  have hc := fun (k : 𝕜) => coefficient_head_eq_polynomial_coeff (k := k) hC hG
  rw [polynomialOfFunction_eq hv] at hd
  simp only [polynomialOfFunction_eq hv] at hc
  refine ⟨_, _, _, hc 0 0 Nat.cast_zero.symm, hc 2 2 (Nat.cast_ofNat (n := 2)).symm,
    hc 4 4 (Nat.cast_ofNat (n := 4)).symm, fun t => ?_⟩
  have h1 : (expand 𝕜 2 p).coeff 1 = 0 := by rw [coeff_expand (by decide)]; simp
  have h3 : (expand 𝕜 2 p).coeff 3 = 0 := by rw [coeff_expand (by decide)]; simp
  rw [← (hg t).2, hv, eval_eq_sum_range' hd]
  simp [Finset.sum_range_succ, h1, h3]

/-- `f(x²)` with the coefficients that `Coeff` reads in it, `f` having degree at most 2. -/
theorem exists_coefficients_of_comp_sq (L : PolynomialLawsNearPoint I P) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hf : IsPolynomialFunction f) {g : PartialFunction 𝕜}
    (hg : ∀ v, g.dom v ∧ g.val v = f.val (v ^ 2))
    (h : I.lt (I.ext.bind polynomialDegree.sym [f.val] []) 2 ∨ 2 = I.ext.bind polynomialDegree.sym [f.val] []) :
    ∃ k0 k2 k4 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [g] [0] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [2] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [2] = k2) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [g] [4] ∧ I.ext.bind polynomialCoefficient.sym [g.val] [4] = k4) ∧
      ∀ t, f.val (t ^ 2) = k0 + k2 * t ^ 2 + k4 * t ^ 4 := by
  have hd := natDegree_lt_succ_of_exponent_head_le L hX 2 (by simpa using h)
  obtain ⟨p, hp⟩ := hf
  have hv : ∀ v, g.val v = (expand 𝕜 2 p).eval v := fun v => by
    rw [(hg v).2, (hp _).2, expand_eval]
  have hG : IsPolynomialFunction g := ⟨_, fun v => ⟨(hg v).1, hv v⟩⟩
  have hc := fun (k : 𝕜) => coefficient_head_eq_polynomial_coeff (k := k) hC hG
  rw [polynomialOfFunction_eq fun v => (hp v).2] at hd
  simp only [polynomialOfFunction_eq hv] at hc
  refine ⟨_, _, _, hc 0 0 Nat.cast_zero.symm, hc 2 2 (Nat.cast_ofNat (n := 2)).symm,
    hc 4 4 (Nat.cast_ofNat (n := 4)).symm, fun t => ?_⟩
  rw [(hp _).2, eval_eq_sum_range' hd]
  simp only [coeff_expand (R := 𝕜) (p := 2) (by decide)]
  simp [Finset.sum_range_succ, ← pow_mul]

end OSR.Toolkit
