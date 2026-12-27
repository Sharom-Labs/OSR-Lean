module

public import OSR.Interp
import OSR.FractionalPower.Semantics

@[expose] public section

/-! # The square root of a complex number with a positive real part. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A number with a positive real part is the principal root of its square. -/
theorem complex_sqrt_unique {z w : ℂ} (hz : 0 < z.re) (h : z ^ 2 = w) : ComplexFunctions.sqrt w = z := by
  subst h
  rw [ComplexFunctions.sqrt]
  exact Complex.sq_cpow_two_inv hz

theorem complex_sqrt_re_pos {w : ℂ} (h : w ∈ Complex.slitPlane) : 0 < (ComplexFunctions.sqrt w).re := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 h).1
  have h3 : (Complex.log w * (2⁻¹ : ℂ)).im = w.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h3]
  constructor <;> linarith

theorem sq_mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left; simp [pow_two, h]; positivity
  · right; simp only [pow_two, Complex.mul_im]
    intro h1
    exact mul_ne_zero hz.ne' h (by linarith)

theorem complex_sqrt_two_re_pos : 0 < (ComplexFunctions.sqrt 2).re :=
  complex_sqrt_re_pos (by simp)

theorem complex_sqrt_two : ComplexFunctions.sqrt 2 = (√2 : ℝ) := by
  refine complex_sqrt_unique (by simp) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]; rfl

end OSR.Toolkit
