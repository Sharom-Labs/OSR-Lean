module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

/-! # Algebra of the normalized quartic logarithm -/

namespace OSR.Toolkit

/-- Normalize the coefficients by `r=5b/(48c)`. The sample normalization
has `(a,b,c,e)=(-71,96,10,1)` and includes either sign of the leading term
before multiplying by the overall scale. -/
def quarticLogQ {K : Type*} [Ring K] (x : K) : K := x ^ 4 + 10 * x ^ 2 + 96 * x - 71

def quarticLogA {K : Type*} [Ring K] (x : K) : K :=
  x ^ 8 + 20 * x ^ 6 + 128 * x ^ 5 + 54 * x ^ 4 + 1408 * x ^ 3 + 3124 * x ^ 2 + 10001

def quarticLogB {K : Type*} [Ring K] (x : K) : K :=
  x ^ 6 + 15 * x ^ 4 + 80 * x ^ 3 + 27 * x ^ 2 + 528 * x + 781

def quarticLogQ' {K : Type*} [Ring K] (x : K) : K := 4 * x ^ 3 + 20 * x + 96

def quarticLogB' {K : Type*} [Ring K] (x : K) : K :=
  6 * x ^ 5 + 60 * x ^ 3 + 240 * x ^ 2 + 54 * x + 528

/-- A positive, constant norm means that neither real logarithm factor
can vanish, including on the locus where the printed derivative used `1/x`. -/
theorem quartic_log_norm {K : Type*} [CommRing K] (x : K) :
    quarticLogA x ^ 2 - quarticLogQ x * quarticLogB x ^ 2 = 143327232 := by
  unfold quarticLogA quarticLogQ quarticLogB
  ring

/-- Differential identity for the logarithm factor. -/
theorem quartic_log_differential {K : Type*} [CommRing K] (x : K) :
    2 * quarticLogQ x * quarticLogB' x + quarticLogQ' x * quarticLogB x =
      16 * x * quarticLogA x := by
  unfold quarticLogQ quarticLogB' quarticLogQ' quarticLogB quarticLogA
  ring

theorem deriv_quartic_logQ {K : Type*} [NontriviallyNormedField K] (x : K) : HasDerivAt quarticLogQ (quarticLogQ' x) x := by
  have h := hasDerivAt_id' x
  refine (((h.pow 4).fun_add ((h.pow 2).const_mul 10)).fun_add (h.const_mul 96)).sub_const 71 |>.congr_deriv ?_
  simp only [quarticLogQ', Pi.pow_apply]
  ring

theorem deriv_quartic_logA {K : Type*} [NontriviallyNormedField K] (x : K) : HasDerivAt quarticLogA (8 * x * quarticLogB x) x := by
  have h := hasDerivAt_id' x
  refine ((((((h.pow 8).fun_add ((h.pow 6).const_mul 20)).fun_add ((h.pow 5).const_mul 128)).fun_add
    ((h.pow 4).const_mul 54)).fun_add ((h.pow 3).const_mul 1408)).fun_add ((h.pow 2).const_mul 3124)).add_const 10001 |>.congr_deriv ?_
  simp only [quarticLogB, Pi.pow_apply]
  ring

theorem deriv_quartic_logB {K : Type*} [NontriviallyNormedField K] (x : K) : HasDerivAt quarticLogB (quarticLogB' x) x := by
  have h := hasDerivAt_id' x
  refine (((((h.pow 6).fun_add ((h.pow 4).const_mul 15)).fun_add ((h.pow 3).const_mul 80)).fun_add
    ((h.pow 2).const_mul 27)).fun_add (h.const_mul 528)).add_const 781 |>.congr_deriv ?_
  simp only [quarticLogB', Pi.pow_apply]
  ring

/-- The two coefficient constraints normalize the quartic to the fixed `Q`. -/
theorem quartic_log_normalize {K : Type*} [Field K] [CharZero K] {a b c e : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (h₁ : 71 * c ^ 2 + 100 * a * e = 0) (h₂ : 1152 * c ^ 3 - 125 * b ^ 2 * e = 0) :
    let r := 5 * b / (48 * c)
    r ≠ 0 ∧ ∀ x, a + b * x + c * x ^ 2 + e * x ^ 4 = e * r ^ 4 * quarticLogQ (x / r) := by
  let r := 5 * b / (48 * c)
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb) (mul_ne_zero (by norm_num) hc)
  have hc' : e * r ^ 2 = c / 10 := by
    dsimp only [r]
    field_simp
    linear_combination -2 * h₂
  have hb' : b = 96 * e * r ^ 3 := by
    rw [show 96 * e * r ^ 3 = 96 * (e * r ^ 2) * r by ring, hc']
    dsimp only [r]
    field_simp
    ring
  have ha' : a = -71 * (e * r ^ 4) := by
    apply (mul_right_cancel₀ he)
    rw [show -71 * (e * r ^ 4) * e = -71 * (e * r ^ 2)^2 by ring, hc']
    linear_combination (1 / 100) * h₁
  refine ⟨hr, fun x => ?_⟩
  calc
    _ = -71 * (e * r ^ 4) + (96 * e * r ^ 3) * x + (10 * (e * r ^ 2)) * x ^ 2 + e * x ^ 4 := by rw [← ha', ← hb', hc']; ring
    _ = e * r ^ 4 * quarticLogQ (x / r) := by unfold quarticLogQ; field_simp [hr]; ring

end OSR.Toolkit
