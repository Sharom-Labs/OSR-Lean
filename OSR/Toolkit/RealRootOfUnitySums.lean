module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import OSR.Toolkit.RootOfUnitySums

@[expose] public section
noncomputable section

/-! # Real-valued binomial partial fractions

Take the real part of each summand after rationalizing its denominator. An angular
shift of half a step covers binomials with the opposite sign without real roots.
-/

namespace OSR.Toolkit
open Finset

def rootSumAngle (N : ℝ) (positive : Bool) (k : ℝ) : ℝ :=
  (2*k - (if positive then 1 else 0))*Real.pi*N⁻¹

def rootSumDen (y θ : ℝ) : ℝ := (1-y*Real.cos θ)^2+(y*Real.sin θ)^2

theorem real_root_sum {N : ℕ} (hN : N ≠ 0) (positive : Bool) (y : ℝ)
    (hy : 1 + (if positive then 1 else -1)*y^N ≠ 0) :
    let θ := rootSumAngle N positive
    (∀ k : ℕ, rootSumDen y (θ (k+1)) ≠ 0) ∧
    ∑ k ∈ range N, (1-y*Real.cos (θ (k+1)))*(rootSumDen y (θ (k+1)))⁻¹ =
      N * (1 + (if positive then 1 else -1)*y^N)⁻¹ := by
  let δ : ℝ := if positive then -Real.pi / N else 0
  let α := Complex.exp ((δ : ℂ) * Complex.I)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hα : α ^ N = if positive then (-1 : ℂ) else 1 := by
    rw [show α = Complex.exp ((δ : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
    cases positive
    · simp [δ]
    · have he : (N : ℂ) * ((δ : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
        simp [δ, Complex.ofReal_div]
        field_simp
      rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have harg : 1 - ((y : ℂ) * α⁻¹)^N = (↑(1 + (if positive then 1 else -1)*y^N) : ℂ) := by
    rw [mul_pow, inv_pow, hα]
    cases positive <;> push_cast <;> norm_num [sub_eq_add_neg]
  have hc : ((y : ℂ) * α⁻¹)^N ≠ 1 := fun h => by
    rw [h, sub_self] at harg
    exact hy (by exact_mod_cast harg.symm)
  obtain ⟨hd, hs⟩ := sum_inv_one_sub_mul_inv_primitive_root_pow hN (Complex.isPrimitiveRoot_exp N hN) hc
  let w (k : ℕ) := 1 - ((y : ℂ)*α⁻¹)*(ζ^(k+1))⁻¹
  have hw (k : ℕ) : w k = 1 - (y : ℂ)*Complex.exp (-(rootSumAngle N positive (k+1) : ℝ)*Complex.I) := by
    dsimp [w, α, ζ, rootSumAngle]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_neg, mul_assoc, ← Complex.exp_add]
    congr 3
    cases positive <;> simp [δ] <;> ring
  have hcoord (k : ℕ) : (w k).re = 1-y*Real.cos (rootSumAngle N positive (k+1)) ∧
      (w k).im = y*Real.sin (rootSumAngle N positive (k+1)) := by
    rw [hw, show -(↑(rootSumAngle N positive (k+1)) : ℂ) = ↑(-rootSumAngle N positive (k+1)) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add, zero_sub,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, mul_neg, neg_neg, neg_zero, add_zero, and_self]
  have hnorm (k : ℕ) : Complex.normSq (w k) = rootSumDen y (rootSumAngle N positive (k+1)) := by
    rw [Complex.normSq_apply, (hcoord k).1, (hcoord k).2, rootSumDen]
    ring
  refine ⟨fun k => hnorm k ▸ (fun h => hd (k+1) (Complex.normSq_eq_zero.1 h)), ?_⟩
  change (∑ k ∈ range N, (w k)⁻¹) = _ at hs
  have hr := congrArg Complex.re hs
  change (Complex.reCLM (∑ k ∈ range N, (w k)⁻¹)) = _ at hr
  rw [map_sum] at hr
  simp only [Complex.reCLM_apply, Complex.inv_re, hnorm, (hcoord _).1, div_eq_mul_inv] at hr
  rwa [harg, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hr

/-- Normalize the binomial and take the angular shift from the sign of `b/a`. -/
theorem real_binomial_root_sum {N : ℕ} (hN : N ≠ 0) {a b v r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a+b*v^N ≠ 0) (hr : r^N = |b*a⁻¹|) :
    let y : ℝ := v*r
    let shift := (1 + b*a⁻¹*|b*a⁻¹|⁻¹)*2⁻¹
    let θ (k : ℝ) := (2*k-shift)*Real.pi*(N : ℝ)⁻¹
    (∀ k : ℕ, rootSumDen y (θ (k+1)) ≠ 0) ∧
    (a*(N : ℝ))⁻¹ * ∑ k ∈ range N, (1-y*Real.cos (θ (k+1)))*(rootSumDen y (θ (k+1)))⁻¹ =
      (a+b*v^N)⁻¹ := by
  let b' := b*a⁻¹
  have hb' : b' ≠ 0 := mul_ne_zero hb (inv_ne_zero ha)
  let y := v*r
  have hNC : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : y^N = v^N*|b'| := by
    dsimp [y]
    rw [mul_pow, hr]
  have factored : ∀ p : Bool, b' = (if p then 1 else -1)*|b'| →
      a + b*v^N = a*(1 + (if p then 1 else -1)*y^N) := by
    intro p he
    have hb'' : a*b' = b := by dsimp [b']; field_simp
    calc
      a + b*v^N = a*(1+b'*v^N) := by rw [← hb'']; ring
      _ = _ := by
        rw [hy]
        exact (congrArg (fun u => a * (1 + u * v ^ N)) he).trans (by ring)
  have shift : ∀ p : Bool, b' = (if p then 1 else -1)*|b'| →
      (1 + b' * |b'|⁻¹) * 2⁻¹ = (if p then 1 else 0) := by
    intro p he
    have hh : b' * |b'|⁻¹ = (if p then 1 else -1) := calc
      _ = ((if p then 1 else -1)*|b'|)*|b'|⁻¹ := congrArg (· * |b'|⁻¹) he
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hb'), mul_one]
    rw [hh]
    cases p <;> norm_num
  obtain ⟨p,hp⟩ : ∃ p : Bool, b' = (if p then 1 else -1)*|b'| := by
    rcases hb'.lt_or_gt with hn | hp
    · exact ⟨false, by simp [abs_of_neg hn]⟩
    · exact ⟨true, by simp [abs_of_pos hp]⟩
  have hF := factored p hp
  have hP := real_root_sum hN p y (right_ne_zero_of_mul (hF ▸ h))
  dsimp only
  change (∀ k : ℕ, rootSumDen y ((2*((k : ℝ)+1)-(1+b'*|b'|⁻¹)*2⁻¹)*Real.pi*(N : ℝ)⁻¹) ≠ 0) ∧ _
  change _ ∧ (a*(N : ℝ))⁻¹ * ∑ k ∈ range N,
    (1-y*Real.cos ((2*((k : ℝ)+1)-(1+b'*|b'|⁻¹)*2⁻¹)*Real.pi*(N : ℝ)⁻¹))*
    (rootSumDen y ((2*((k : ℝ)+1)-(1+b'*|b'|⁻¹)*2⁻¹)*Real.pi*(N : ℝ)⁻¹))⁻¹ = _
  rw [shift p hp]
  refine ⟨hP.1, ?_⟩
  have hs := hP.2
  unfold rootSumAngle at hs
  rw [hs, hF, mul_inv, mul_inv]
  generalize (1 + (if p = true then 1 else -1) * y ^ N)⁻¹ = w
  rw [mul_assoc, ← mul_assoc _ (N : ℝ), inv_mul_cancel₀ hNC, one_mul]

end OSR.Toolkit
