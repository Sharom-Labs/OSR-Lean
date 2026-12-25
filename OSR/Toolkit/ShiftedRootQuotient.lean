module

public import OSR.HeadSemantics
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# The square root of `2 y / (1 + y)`

`√(2 y / (1 + y)) = √2 √y / √(1 + y)` for principal roots, wherever `√y` and `√(1 + y)` have values that are not 0.
Over ℂ the arguments of `√y` and `√(1 + y)` have the same sign, so that the quotient has a positive real part.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The square root of `2 y / (1 + y)`, and facts about square roots used with it. -/
structure ShiftedRootQuotientLaws {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  neg_one : ¬ I.rootDefined (-1) 2
  two : I.lt 0 2
  mul : ∀ d u, I.lt 0 d → I.rootDefined (d * u) 2 → I.rootDefined u 2 ∧ I.root (d * u) 2 = I.root d 2 * I.root u 2
  quotient : ∀ y : 𝕜, I.rootDefined y 2 → y ≠ 0 → I.rootDefined (1 + y) 2 → 1 + y ≠ 0 →
    I.rootDefined (2 * y * (1 + y)⁻¹) 2 ∧ I.root (2 * y * (1 + y)⁻¹) 2 * I.root (1 + y) 2 = I.root 2 2 * I.root y 2

theorem shiftedRootQuotientLaws_real {E : HeadInterpretation ℝ} : ShiftedRootQuotientLaws (FieldInterpretation.real.withHeadInterpretation E) where
  neg_one h := absurd h.2 (by norm_num)
  two := show (0 : ℝ) < 2 by norm_num
  mul := (EllipticRadicandLaws.real E).mul
  quotient := by
    intro y hy y0 hz z0
    have h1 : (0 : ℝ) ≤ y := hy.2
    have h2 : (0 : ℝ) < 1 + y := by linarith
    refine ⟨⟨hy.1, by positivity⟩, ?_⟩
    show √(2 * y * (1 + y)⁻¹) * √(1 + y) = √2 * √y
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num), inv_mul_cancel_right₀ z0]

theorem re_cpow_half_pos {u : ℂ} (hu : u ∈ Complex.slitPlane) : 0 < (u ^ (2⁻¹ : ℂ)).re := by
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.mem_slitPlane_iff_arg.1 hu).1
  have e : (Complex.log u * 2⁻¹).im = Complex.arg u / 2 := by
    rw [← Complex.log_im u]; simp [Complex.mul_im]; ring
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [e]
  constructor <;> linarith

private theorem square_mem_slitPlane_of_re_pos {z : ℂ} (h : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h0 : z.im = 0
  · left
    simp [pow_two, h0, h]
  · right
    simp [pow_two]
    intro h1
    rcases (show z.re = 0 ∨ z.im = 0 by
      rw [← mul_eq_zero]
      linarith [mul_comm z.im z.re]) with h2 | h2
    · exact h.ne' h2
    · exact h0 h2

/-- `√y / √(1 + y)` has a positive real part. -/
theorem re_mul_inv_pos_of_sq_eq_one_add_sq {p s : ℂ} (hp : 0 < p.re) (hs : 0 < s.re) (h : s ^ 2 = 1 + p ^ 2) : 0 < (p * s⁻¹).re := by
  have h1 : s.re * s.im = p.re * p.im := by
    have := congrArg Complex.im h
    simp [pow_two] at this
    linarith
  have s0 : 0 < Complex.normSq s := Complex.normSq_pos.2 fun h => by simp [h] at hs
  have h2 : 0 ≤ p.im * s.im := by
    have h3 : 0 ≤ s.re * (p.im * s.im) := by
      rw [show s.re * (p.im * s.im) = p.re * (p.im * p.im) by linear_combination p.im * h1]
      exact mul_nonneg hp.le (mul_self_nonneg _)
    exact nonneg_of_mul_nonneg_right h3 hs
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im,
    show p.re * (s.re / Complex.normSq s) - p.im * (-s.im / Complex.normSq s) = (p.re * s.re + p.im * s.im) / Complex.normSq s by ring]
  exact div_pos (by nlinarith [mul_pos hp hs]) s0

theorem shiftedRootQuotientLaws_complex {E : HeadInterpretation ℂ} : ShiftedRootQuotientLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  neg_one h := by
    rcases h.2 with h | h
    · rcases Complex.mem_slitPlane_iff.1 h with h | h <;> norm_num at h
    · norm_num at h
  two := show (0 : ℂ).im = 0 ∧ (2 : ℂ).im = 0 ∧ (0 : ℂ).re < (2 : ℂ).re by simp
  mul := (EllipticRadicandLaws.complex E).mul
  quotient := by
    have L := InterpretationLaws.complexWithHeads E
    intro y hy y0 hz z0
    have r : ∀ u : ℂ, u ≠ 0 → (FieldInterpretation.complex.withHeadInterpretation E).root u 2 = u ^ (2⁻¹ : ℂ) := fun u h => (L.pow_half u h).symm
    have e1 := L.root_sq _ hy
    have e2 := L.root_sq _ hz
    have k1 := re_cpow_half_pos (hy.2.resolve_right y0)
    have k2 := re_cpow_half_pos (hz.2.resolve_right z0)
    have k3 : (0 : ℝ) < √2 := by positivity
    rw [← r _ y0] at k1
    rw [← r _ z0] at k2
    have e3 : (FieldInterpretation.complex.withHeadInterpretation E).root 2 2 = ((√2 : ℝ) : ℂ) := by
      have t2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      refine (r _ two_ne_zero).trans ((congrArg (· ^ (2⁻¹ : ℂ)) t2.symm).trans ?_)
      exact Complex.sq_cpow_two_inv (by rw [Complex.ofReal_re]; exact k3)
    generalize hP : (FieldInterpretation.complex.withHeadInterpretation E).root y 2 = p at *
    generalize hS : (FieldInterpretation.complex.withHeadInterpretation E).root (1 + y) 2 = s at *
    have k4 := re_mul_inv_pos_of_sq_eq_one_add_sq k1 k2 (by rw [e1, e2])
    have s0 : s ≠ 0 := fun h => by simp [h] at k2
    have k5 : 0 < (((√2 : ℝ) : ℂ) * (p * s⁻¹)).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_pos k3 k4
    have e4 : 2 * y * (1 + y)⁻¹ = (((√2 : ℝ) : ℂ) * (p * s⁻¹)) ^ 2 := by
      have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [mul_pow, this, mul_pow, inv_pow, e1, e2]
      ring
    have m0 : 2 * y * (1 + y)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero y0) (inv_ne_zero z0)
    refine ⟨⟨hy.1, .inl (e4 ▸ square_mem_slitPlane_of_re_pos k5)⟩, ?_⟩
    rw [r _ m0, e4, Complex.sq_cpow_two_inv k5, e3]
    field_simp

end OSR.Toolkit
