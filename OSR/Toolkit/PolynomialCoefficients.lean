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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {f : PFun 𝕜}

/-- A polynomial of degree at most 2, with its coefficients. -/
theorem coefficients_two (L : PolyLaws I P) (hC : I.ext.Gives coefficient.sym coeffMeaning)
    (hX : I.ext.Gives exponent.sym exponMeaning) (hf : IsPoly f)
    (h : I.lt (I.ext.bind exponent.sym [f.val] []) 2 ∨ 2 = I.ext.bind exponent.sym [f.val] []) :
    ∃ k0 k1 k2 : 𝕜,
      (I.ext.bindDefined coefficient.sym [f] [0] ∧ I.ext.bind coefficient.sym [f.val] [0] = k0) ∧
      (I.ext.bindDefined coefficient.sym [f] [1] ∧ I.ext.bind coefficient.sym [f.val] [1] = k1) ∧
      (I.ext.bindDefined coefficient.sym [f] [2] ∧ I.ext.bind coefficient.sym [f.val] [2] = k2) ∧
      ∀ t, f.val t = k0 + k1 * t + k2 * t ^ 2 :=
  ⟨_, _, _, ⟨(coeff_eq hC hf 0 Nat.cast_zero.symm).1, rfl⟩,
    ⟨(coeff_eq hC hf 1 Nat.cast_one.symm).1, rfl⟩,
    ⟨(coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1, rfl⟩,
    eval_two hC hf (natDegree_lt L hX 2 (by simpa using h))⟩

/-- A polynomial of degree at most 3, with its coefficients. -/
theorem coefficients_three (L : PolyLaws I P) (hC : I.ext.Gives coefficient.sym coeffMeaning)
    (hX : I.ext.Gives exponent.sym exponMeaning) (hf : IsPoly f)
    (h : I.lt (I.ext.bind exponent.sym [f.val] []) 3 ∨ 3 = I.ext.bind exponent.sym [f.val] []) :
    ∃ k0 k1 k2 k3 : 𝕜,
      (I.ext.bindDefined coefficient.sym [f] [0] ∧ I.ext.bind coefficient.sym [f.val] [0] = k0) ∧
      (I.ext.bindDefined coefficient.sym [f] [1] ∧ I.ext.bind coefficient.sym [f.val] [1] = k1) ∧
      (I.ext.bindDefined coefficient.sym [f] [2] ∧ I.ext.bind coefficient.sym [f.val] [2] = k2) ∧
      (I.ext.bindDefined coefficient.sym [f] [3] ∧ I.ext.bind coefficient.sym [f.val] [3] = k3) ∧
      ∀ t, f.val t = k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 :=
  ⟨_, _, _, _, ⟨(coeff_eq hC hf 0 Nat.cast_zero.symm).1, rfl⟩,
    ⟨(coeff_eq hC hf 1 Nat.cast_one.symm).1, rfl⟩,
    ⟨(coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1, rfl⟩,
    ⟨(coeff_eq hC hf 3 (Nat.cast_ofNat (n := 3)).symm).1, rfl⟩,
    eval_three hC hf (natDegree_lt L hX 3 (by simpa using h))⟩

/-- A polynomial in `x²` of degree at most 4, with its coefficients. -/
theorem coefficients_even (L : PolyLaws I P) (hC : I.ext.Gives coefficient.sym coeffMeaning)
    (hX : I.ext.Gives exponent.sym exponMeaning) (hf : IsPoly f) {g : PFun 𝕜}
    (hg : ∀ v, g.dom v ∧ g.val v = f.val (v ^ 2))
    (h : I.lt (I.ext.bind exponent.sym [g.val] []) 4 ∨ 4 = I.ext.bind exponent.sym [g.val] []) :
    ∃ k0 k2 k4 : 𝕜,
      (I.ext.bindDefined coefficient.sym [g] [0] ∧ I.ext.bind coefficient.sym [g.val] [0] = k0) ∧
      (I.ext.bindDefined coefficient.sym [g] [2] ∧ I.ext.bind coefficient.sym [g.val] [2] = k2) ∧
      (I.ext.bindDefined coefficient.sym [g] [4] ∧ I.ext.bind coefficient.sym [g.val] [4] = k4) ∧
      ∀ t, f.val (t ^ 2) = k0 + k2 * t ^ 2 + k4 * t ^ 4 := by
  obtain ⟨p, hp⟩ := hf
  have hv : ∀ v, g.val v = (expand 𝕜 2 p).eval v := fun v => by
    rw [(hg v).2, (hp _).2, expand_eval]
  have hG : IsPoly g := ⟨_, fun v => ⟨(hg v).1, hv v⟩⟩
  have hd := natDegree_lt L hX 4 (by simpa using h)
  have hc := fun (k : 𝕜) => coeff_eq (k := k) hC hG
  rw [toPoly_eq hv] at hd
  simp only [toPoly_eq hv] at hc
  refine ⟨_, _, _, hc 0 0 Nat.cast_zero.symm, hc 2 2 (Nat.cast_ofNat (n := 2)).symm,
    hc 4 4 (Nat.cast_ofNat (n := 4)).symm, fun t => ?_⟩
  have h1 : (expand 𝕜 2 p).coeff 1 = 0 := by rw [coeff_expand (by decide)]; simp
  have h3 : (expand 𝕜 2 p).coeff 3 = 0 := by rw [coeff_expand (by decide)]; simp
  rw [← (hg t).2, hv, eval_eq_sum_range' hd]
  simp [Finset.sum_range_succ, h1, h3]

/-- `f(x²)` with the coefficients that `Coeff` reads in it, `f` having degree at most 2. -/
theorem coefficients_even_two (L : PolyLaws I P) (hC : I.ext.Gives coefficient.sym coeffMeaning)
    (hX : I.ext.Gives exponent.sym exponMeaning) (hf : IsPoly f) {g : PFun 𝕜}
    (hg : ∀ v, g.dom v ∧ g.val v = f.val (v ^ 2))
    (h : I.lt (I.ext.bind exponent.sym [f.val] []) 2 ∨ 2 = I.ext.bind exponent.sym [f.val] []) :
    ∃ k0 k2 k4 : 𝕜,
      (I.ext.bindDefined coefficient.sym [g] [0] ∧ I.ext.bind coefficient.sym [g.val] [0] = k0) ∧
      (I.ext.bindDefined coefficient.sym [g] [2] ∧ I.ext.bind coefficient.sym [g.val] [2] = k2) ∧
      (I.ext.bindDefined coefficient.sym [g] [4] ∧ I.ext.bind coefficient.sym [g.val] [4] = k4) ∧
      ∀ t, f.val (t ^ 2) = k0 + k2 * t ^ 2 + k4 * t ^ 4 := by
  have hd := natDegree_lt L hX 2 (by simpa using h)
  obtain ⟨p, hp⟩ := hf
  have hv : ∀ v, g.val v = (expand 𝕜 2 p).eval v := fun v => by
    rw [(hg v).2, (hp _).2, expand_eval]
  have hG : IsPoly g := ⟨_, fun v => ⟨(hg v).1, hv v⟩⟩
  have hc := fun (k : 𝕜) => coeff_eq (k := k) hC hG
  rw [toPoly_eq fun v => (hp v).2] at hd
  simp only [toPoly_eq hv] at hc
  refine ⟨_, _, _, hc 0 0 Nat.cast_zero.symm, hc 2 2 (Nat.cast_ofNat (n := 2)).symm,
    hc 4 4 (Nat.cast_ofNat (n := 4)).symm, fun t => ?_⟩
  rw [(hp _).2, eval_eq_sum_range' hd]
  simp only [coeff_expand (R := 𝕜) (p := 2) (by decide)]
  simp [Finset.sum_range_succ, ← pow_mul]

end OSR.Toolkit
