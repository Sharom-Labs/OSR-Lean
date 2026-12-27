module

public import OSR.Interp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linter.Style
import OSR.Core.Calculus

@[expose] public section

/-! # Derivatives of the complex square root, arcsine, and inverse hyperbolic sine. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

namespace FnC
open OSR.ComplexFunctions

theorem sqrt_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 < (sqrt w).re := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  rw [sqrt, Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have h1 := Complex.neg_pi_lt_arg w
  have h2 : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 hw).1
  have him : (Complex.log w * 2⁻¹).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [him]
  constructor <;> linarith

theorem re_pos_of_mul_eq_one {w v : ℂ} (h : w * v = 1) (hs : 0 < (w + v).re) : 0 < w.re := by
  have hv : v = w⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
  by_contra hle
  push Not at hle
  have : v.re ≤ 0 := by
    rw [hv, Complex.inv_re]
    exact div_nonpos_of_nonpos_of_nonneg hle (Complex.normSq_nonneg w)
  rw [Complex.add_re] at hs
  linarith

theorem sqrt_sq (w : ℂ) : sqrt w ^ 2 = w := Complex.cpow_ofNat_inv_pow w 2

theorem sqrt_ne_zero {w : ℂ} (hw : w ∈ Complex.slitPlane) : sqrt w ≠ 0 := by
  intro h; have := sqrt_re_pos hw; rw [h] at this; simp at this

theorem hasStrictDerivAt_sqrt_comp {f : ℂ → ℂ} {f' z : ℂ} (hf : HasStrictDerivAt f f' z)
    (hz : f z ∈ Complex.slitPlane) :
    HasStrictDerivAt (fun w => sqrt (f w)) (f' / (2 * sqrt (f z))) z := by
  have h0 : f z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hs := sqrt_sq (f z)
  have hs0 := sqrt_ne_zero hz
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (2⁻¹ : ℂ)) hz).comp z hf
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  show 2⁻¹ * (sqrt (f z) / f z) * f' = f' / (2 * sqrt (f z))
  generalize sqrt (f z) = s at hs hs0 ⊢
  rw [← hs]
  field_simp

theorem hasStrictDerivAt_arcsin {z : ℂ} (hz : (1 - z ^ 2) ∈ Complex.slitPlane) :
    HasStrictDerivAt arcsin (1 / sqrt (1 - z ^ 2)) z := by
  have hu : HasStrictDerivAt (fun w : ℂ => 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasStrictDerivAt_pow 2 z).const_sub 1
  have hsq := hasStrictDerivAt_sqrt_comp hu hz
  have hg := ((hasStrictDerivAt_id z).const_mul Complex.I).add hsq
  have hs := sqrt_sq (1 - z ^ 2)
  have hs0 := sqrt_ne_zero hz
  have hre := sqrt_re_pos hz
  have hgw : Complex.I * z + sqrt (1 - z ^ 2) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    refine re_pos_of_mul_eq_one (v := -Complex.I * z + sqrt (1 - z ^ 2)) ?_ ?_
    · linear_combination hs + (-z ^ 2) * Complex.I_sq
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
        Complex.neg_im]
      linarith
  have hg0 := Complex.slitPlane_ne_zero hgw
  have hl := (hg.clog hgw).const_mul (-Complex.I)
  refine hl.congr_deriv ?_
  show -Complex.I * ((Complex.I * 1 + -(2 * z) / (2 * sqrt (1 - z ^ 2))) /
      (Complex.I * z + sqrt (1 - z ^ 2))) = 1 / sqrt (1 - z ^ 2)
  generalize sqrt (1 - z ^ 2) = s at hs hs0 hg0 ⊢
  field_simp
  first
    | (linear_combination (-2 * s ^ 2) * Complex.I_sq)
    | (linear_combination (2 * s ^ 2) * Complex.I_sq)
    | (linear_combination (-s ^ 2) * Complex.I_sq)
    | (linear_combination (s ^ 2) * Complex.I_sq)
    | (linear_combination (-2 * s) * Complex.I_sq)
    | (linear_combination (2 * s) * Complex.I_sq)
    | (linear_combination (-s) * Complex.I_sq)
    | (linear_combination s * Complex.I_sq)
    | (linear_combination (-2) * Complex.I_sq)
    | (linear_combination 2 * Complex.I_sq)
    | (linear_combination (-1) * Complex.I_sq)
    | (linear_combination 1 * Complex.I_sq)
    | (linear_combination (-4 * s ^ 2) * Complex.I_sq)
    | (linear_combination (4 * s ^ 2) * Complex.I_sq)

theorem hasStrictDerivAt_arcsinh {z : ℂ} (hz : (z ^ 2 + 1) ∈ Complex.slitPlane) :
    HasStrictDerivAt arcsinh (1 / sqrt (z ^ 2 + 1)) z := by
  have hu : HasStrictDerivAt (fun w : ℂ => w ^ 2 + 1) (2 * z) z := by
    simpa using (hasStrictDerivAt_pow 2 z).add_const 1
  have hsq := hasStrictDerivAt_sqrt_comp hu hz
  have hg := (hasStrictDerivAt_id z).add hsq
  have hs := sqrt_sq (z ^ 2 + 1)
  have hs0 := sqrt_ne_zero hz
  have hre := sqrt_re_pos hz
  have hgw : z + sqrt (z ^ 2 + 1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    refine re_pos_of_mul_eq_one (v := -z + sqrt (z ^ 2 + 1)) ?_ ?_
    · linear_combination hs
    · simp only [Complex.add_re, Complex.neg_re]
      linarith
  have hg0 := Complex.slitPlane_ne_zero hgw
  refine (hg.clog hgw).congr_deriv ?_
  show (1 + 2 * z / (2 * sqrt (z ^ 2 + 1))) / (z + sqrt (z ^ 2 + 1)) = 1 / sqrt (z ^ 2 + 1)
  generalize sqrt (z ^ 2 + 1) = s at hs hs0 hg0 ⊢
  first | (field_simp; done) | (field_simp; ring)

end FnC

end OSR.SymbolicDerivative
