module

public import OSR.Interp

@[expose] public section
noncomputable section

/-! The complex square root at nonnegative real numbers and at small literals. -/

namespace OSR.Toolkit

section
open OSR Filter Topology

theorem complex_sqrt_eq_zero (z : ℂ) : ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [ComplexFunctions.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem complex_sqrt_one : ComplexFunctions.sqrt 1 = 1 := by simp [ComplexFunctions.sqrt]

theorem complex_sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : ComplexFunctions.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

theorem complex_sqrt_two_eq_ofReal_sqrt_two : ComplexFunctions.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 2) (by norm_num)

theorem complex_sqrt_inv_two : ComplexFunctions.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_three : ComplexFunctions.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 3) (by norm_num)

theorem complex_sqrt_inv_three : ComplexFunctions.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_four : ComplexFunctions.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 4) (by norm_num)

theorem complex_sqrt_inv_four : ComplexFunctions.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_five : ComplexFunctions.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 5) (by norm_num)

theorem complex_sqrt_inv_five : ComplexFunctions.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_six : ComplexFunctions.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 6) (by norm_num)

theorem complex_sqrt_inv_six : ComplexFunctions.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_seven : ComplexFunctions.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 7) (by norm_num)

theorem complex_sqrt_inv_seven : ComplexFunctions.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_eight : ComplexFunctions.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 8) (by norm_num)

theorem complex_sqrt_inv_eight : ComplexFunctions.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 9) (by norm_num)

theorem complex_sqrt_inv_nine : ComplexFunctions.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_ten : ComplexFunctions.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 10) (by norm_num)

theorem complex_sqrt_inv_ten : ComplexFunctions.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_eleven : ComplexFunctions.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 11) (by norm_num)

theorem complex_sqrt_inv_eleven : ComplexFunctions.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem complex_sqrt_twelve : ComplexFunctions.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := 12) (by norm_num)

theorem complex_sqrt_inv_twelve : ComplexFunctions.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using complex_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

end

/-- The principal square root on the negative real axis uses the upper argument. -/
theorem complex_sqrt_neg_four : ComplexFunctions.sqrt (-4 : ℂ) = 2 * Complex.I := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)]
  rw [show (-4 : ℂ) = ((4 : ℝ) : ℂ) * (-1) by norm_num, Complex.log_ofReal_mul (by norm_num) (by norm_num),
    Complex.log_neg_one, add_mul, Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I * 2⁻¹ = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
  have hs := complex_sqrt_ofReal (show (0 : ℝ) ≤ 4 by norm_num)
  have e : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at hs
  congr 1
  have hs' : ComplexFunctions.sqrt ((4 : ℝ) : ℂ) = 2 := by simpa using hs
  calc
    Complex.exp ((Real.log 4 : ℂ) * 2⁻¹) = ComplexFunctions.sqrt ((4 : ℝ) : ℂ) := by
      rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 := hs'

end OSR.Toolkit
