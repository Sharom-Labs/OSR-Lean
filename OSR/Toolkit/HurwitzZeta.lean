module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import OSR.Toolkit.PolyGamma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import OSR.Toolkit.SegmentPrimitive

@[expose] public section

/-!
# The Hurwitz zeta function `ζ(s, a)` for `Re a > 0`

For `Re s > 1` it is `Σ (n + a)^(-s)`.  The value for every other `s ≠ 1` comes from
`∂ζ(s, a)/∂a = -s ζ(s + 1, a)` and `ζ(s, 1) = ζ(s)`, Mathlib's Riemann zeta function:

  `ζ(s, a) = ζ(s) - s ∫₁ᵃ ζ(s + 1, t) dt`,

used as often as needed to reach `Re s > 1`; it starts from `ζ(0, a) = 1/2 - a` if `s` is an integer
`≤ 0`.  `hasDerivAt_hurwitz` is the derivative in `a`, and `hurwitzZetaContinuation_two` is `ζ(2, a) = ψ⁽¹⁾(a)`.
-/

namespace OSR.Toolkit

open Complex Filter Topology Set OSR.ThirdParty.LeanDLMF

theorem isOpen_lt_re (δ : ℝ) : IsOpen {a : ℂ | δ < a.re} := isOpen_lt continuous_const continuous_re

theorem isPreconnected_lt_re (δ : ℝ) : IsPreconnected {a : ℂ | δ < a.re} :=
  (convex_halfSpace_re_gt δ).isPreconnected

theorem natCast_add_ne_zero {a : ℂ} (ha : 0 < a.re) (n : ℕ) : (n : ℂ) + a ≠ 0 := fun h => by
  have := congrArg re h
  simp only [add_re, natCast_re, zero_re] at this
  linarith [n.cast_nonneg (α := ℝ)]

/-- The terms of the series, uniformly for `Re a > δ`. -/
theorem norm_natCast_add_cpow_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ < a.re) {s : ℂ}
    (hs : 0 < s.re) (n : ℕ) :
    ‖((n : ℂ) + a) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) := by
  have h0 := natCast_add_ne_zero (hδ.trans ha) n
  have hp : 0 < (n : ℝ) + δ := by positivity
  have h1 : (n : ℝ) + δ ≤ ‖(n : ℂ) + a‖ :=
    le_trans (by simp only [add_re, natCast_re]; linarith) (re_le_norm ((n : ℂ) + a))
  rw [norm_cpow_of_ne_zero h0, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg, abs_of_pos hp,
    mul_comm, one_div, ← Real.rpow_neg hp.le]
  refine mul_le_mul (Real.exp_le_exp.2 ?_)
    (Real.rpow_le_rpow_of_nonpos hp h1 (by linarith)) (by positivity) (by positivity)
  calc -(arg (n + a) * -s.im) ≤ |arg (n + a) * s.im| := by
        rw [mul_neg, neg_neg]; exact le_abs_self _
    _ ≤ Real.pi * |s.im| := by
        rw [abs_mul]; gcongr; exact abs_arg_le_pi _

theorem summable_natCast_add_bound {δ : ℝ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) :=
  ((Real.summable_one_div_nat_add_rpow δ s.re).2 hs).mul_left _

/-- `Σ (n + a)^(-s)`. -/
noncomputable def hurwitzSeries (s a : ℂ) : ℂ := ∑' n : ℕ, ((n : ℂ) + a) ^ (-s)

theorem hasDerivAt_hurwitzSeries {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) :
    HasDerivAt (hurwitzSeries s) (-s * hurwitzSeries (s + 1) a) a := by
  have hδ : 0 < a.re / 2 := by linarith
  have hs1 : 1 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have h0 : ∀ n : ℕ, ‖((n : ℂ) + a) ^ (-s)‖ ≤ _ :=
    norm_natCast_add_cpow_le hδ (by linarith) (by linarith)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) y => ((n : ℂ) + y) ^ (-s))
    (g' := fun (n : ℕ) y => -s * ((n : ℂ) + y) ^ (-(s + 1)))
    ((summable_natCast_add_bound (δ := a.re / 2) hs1).mul_left ‖-s‖)
    (isOpen_lt_re (a.re / 2)) (isPreconnected_lt_re _) (fun n y hy => ?_) (fun n y hy => ?_)
    (y₀ := a) (by simp only [mem_ofPred_eq]; linarith)
    (.of_norm_bounded (summable_natCast_add_bound (δ := a.re / 2) hs) h0)
    (y := a) (by simp only [mem_ofPred_eq]; linarith)
  · rw [hurwitzSeries, ← tsum_mul_left]
    exact h
  · have hy' : 0 < y.re := hδ.trans hy
    have h2 : (n : ℂ) + y ∈ slitPlane := .inl (by
      simp only [add_re, natCast_re]; positivity)
    refine (((hasDerivAt_id y).const_add (n : ℂ)).cpow_const (c := -s) h2).congr_deriv ?_
    rw [mul_one, show -s - 1 = -(s + 1) by ring]
    rfl
  · rw [norm_mul]
    gcongr
    exact norm_natCast_add_cpow_le hδ hy (by linarith) n

theorem hurwitzSeries_one {s : ℂ} (hs : 1 < s.re) : hurwitzSeries s 1 = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hurwitzSeries]
  simp [cpow_neg]

/-- `k` steps of the recursion. -/
noncomputable def hurwitzZetaRecursion : ℕ → ℂ → ℂ → ℂ
  | 0, s, a => hurwitzSeries s a
  | k + 1, s, a => if s = 0 then 1 / 2 - a
      else riemannZeta s - s * primitive (fun w => hurwitzZetaRecursion k (s + 1) (1 + w)) (a - 1)

/-- The number of steps to `Re s > 1`. -/
noncomputable def hurwitzZetaRecursionDepth (s : ℂ) : ℕ := ⌊2 - s.re⌋₊

theorem one_lt_re_of_hurwitzZetaRecursionDepth_eq_zero {s : ℂ} (h : hurwitzZetaRecursionDepth s = 0) : 1 < s.re := by
  have := Nat.floor_eq_zero.1 h
  linarith

theorem hurwitzZetaRecursionDepth_eq_zero {s : ℂ} (h : 1 < s.re) : hurwitzZetaRecursionDepth s = 0 :=
  Nat.floor_eq_zero.2 (by linarith)

theorem hurwitzZetaRecursionDepth_add_one {s : ℂ} {k : ℕ} (h : hurwitzZetaRecursionDepth s = k + 1) :
    hurwitzZetaRecursionDepth (s + 1) = k := by
  rw [hurwitzZetaRecursionDepth, show 2 - (s + 1).re = 2 - s.re - 1 by simp only [add_re, one_re]; ring,
    Nat.floor_sub_one]
  exact Nat.sub_eq_of_eq_add h

/-- The Hurwitz zeta function `ζ(s, a)`, for `s ≠ 1` and `Re a > 0`. -/
noncomputable def hurwitzZetaContinuation (s a : ℂ) : ℂ := hurwitzZetaRecursion (hurwitzZetaRecursionDepth s) s a

/-- The integral along the segment from `1` of a function holomorphic for `Re > 0`. -/
theorem hasDerivAt_primitive_from_one_of_re_pos {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {a | 0 < a.re}) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (fun v => primitive (fun w => f (1 + w)) (v - 1)) (f z) z := by
  have h1 := hasDerivAt_primitive_of_segment (f := fun w => f (1 + w)) (z := z - 1)
    ((isOpen_lt_re 0).preimage (by fun_prop : Continuous fun w : ℂ => 1 + w))
    (hf.comp (by fun_prop) fun w hw => hw) fun t ht => by
      simp only [mem_preimage, mem_ofPred_eq, add_re, one_re, re_ofReal_mul, sub_re]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith [mul_pos h hz, ht.2]
  have h2 := h1.comp z ((hasDerivAt_id z).sub_const 1)
  rw [add_sub_cancel, mul_one] at h2
  exact h2

/-- `∂ζ(s, a)/∂a = -s ζ(s + 1, a)`, for `s ≠ 0, 1`. -/
theorem hasDerivAt_hurwitz {s a : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (ha : 0 < a.re) :
    HasDerivAt (hurwitzZetaContinuation s) (-s * hurwitzZetaContinuation (s + 1) a) a := by
  suffices H : ∀ k : ℕ, ∀ s : ℂ, s ≠ 1 → hurwitzZetaRecursionDepth s = k → ∀ a : ℂ, 0 < a.re →
      DifferentiableAt ℂ (hurwitzZetaRecursion k s) a ∧
        (s ≠ 0 → HasDerivAt (hurwitzZetaRecursion k s) (-s * hurwitzZetaContinuation (s + 1) a) a) from
    (H _ s h1 rfl a ha).2 h0
  clear h0 h1 ha s a
  intro k
  induction k with
  | zero =>
    intro s _ hk a ha
    have hs := one_lt_re_of_hurwitzZetaRecursionDepth_eq_zero hk
    have h := hasDerivAt_hurwitzSeries hs ha
    refine ⟨h.differentiableAt, fun _ => ?_⟩
    rw [hurwitzZetaContinuation, hurwitzZetaRecursionDepth_eq_zero (by simp only [add_re, one_re]; linarith)]
    exact h
  | succ k ih =>
    intro s h1 hk a ha
    by_cases h0 : s = 0
    · subst h0
      refine ⟨?_, fun h => absurd rfl h⟩
      have : hurwitzZetaRecursion (k + 1) 0 = fun a => 1 / 2 - a := by funext a; simp [hurwitzZetaRecursion]
      rw [this]
      fun_prop
    have hd := hurwitzZetaRecursionDepth_add_one hk
    have hf : DifferentiableOn ℂ (hurwitzZetaRecursion k (s + 1)) {a | 0 < a.re} := fun b hb =>
      (ih (s + 1) (by simpa using h0) hd b hb).1.differentiableWithinAt
    have h := ((hasDerivAt_primitive_from_one_of_re_pos hf ha).const_mul s).const_sub (riemannZeta s)
    have he : hurwitzZetaRecursion (k + 1) s = fun a => riemannZeta s -
        s * primitive (fun w => hurwitzZetaRecursion k (s + 1) (1 + w)) (a - 1) := by
      funext a; simp [hurwitzZetaRecursion, h0]
    rw [he, hurwitzZetaContinuation, hd]
    exact ⟨h.differentiableAt, fun _ => h.congr_deriv (by ring)⟩

/-- `ζ(s, 1) = ζ(s)`. -/
theorem hurwitzZetaContinuation_one {s : ℂ} (h1 : s ≠ 1) : hurwitzZetaContinuation s 1 = riemannZeta s := by
  rw [hurwitzZetaContinuation]
  rcases hk : hurwitzZetaRecursionDepth s with _ | k
  · exact hurwitzSeries_one (one_lt_re_of_hurwitzZetaRecursionDepth_eq_zero hk)
  · by_cases h0 : s = 0
    · subst h0; rw [hurwitzZetaRecursion, riemannZeta_zero]; norm_num
    · simp [hurwitzZetaRecursion, h0, primitive]

/-! ### `ζ(2, a) = ψ⁽¹⁾(a)` -/

/-- The terms of `log Γ(1 + a)`, from Euler's limit. -/
noncomputable def logGammaTerm (n : ℕ) (a : ℂ) : ℂ :=
  a * (Real.log ((n + 2) / (n + 1)) : ℂ) - log (1 + a / (n + 1))

/-- Their derivatives. -/
noncomputable def logGammaTermDerivative (n : ℕ) (a : ℂ) : ℂ :=
  (Real.log ((n + 2) / (n + 1)) : ℂ) - (n + 1 + a)⁻¹

theorem natCast_add_one_add_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) : (n : ℂ) + 1 + a ≠ 0 := by
  simpa using natCast_add_ne_zero ha (n + 1)

theorem hasDerivAt_log_gamma_series_term {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    HasDerivAt (logGammaTerm n) (logGammaTermDerivative n a) a := by
  have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h0 := natCast_add_one_add_ne_zero_of_re_pos ha n
  have hs : 1 + a / (n + 1) ∈ slitPlane := .inl (by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, add_re, one_re, div_ofReal_re]
    positivity)
  have h1 : HasDerivAt (fun y : ℂ => 1 + y / (n + 1)) (1 / (n + 1)) a :=
    ((hasDerivAt_id' a).div_const ((n : ℂ) + 1)).const_add 1
  refine (((hasDerivAt_id' a).mul_const _).fun_sub (h1.clog hs)).congr_deriv ?_
  rw [logGammaTermDerivative, one_mul]
  congr 1
  field_simp

theorem norm_logGammaTermDerivative_le {a : ℂ} {R : ℝ} (ha : 0 < a.re) (hR : ‖a‖ ≤ R) (n : ℕ) :
    ‖logGammaTermDerivative n a‖ ≤ (1 + R) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn' : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h0 := natCast_add_one_add_ne_zero_of_re_pos ha n
  have hlog : |Real.log ((n + 2) / (n + 1)) - 1 / (n + 1)| ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    have e1 : ((n : ℝ) + 2) / (n + 1) - 1 = 1 / (n + 1) := by field_simp; ring
    have e2 : 1 - (((n : ℝ) + 2) / (n + 1))⁻¹ = 1 / (n + 2) := by field_simp; ring
    have e3 : 1 / ((n : ℝ) + 1) - 1 / (n + 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [div_sub_div _ _ hn.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  have hge : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + a‖ :=
    le_trans (by simp only [add_re, natCast_re, one_re]; linarith) (re_le_norm ((n : ℂ) + 1 + a))
  have e : logGammaTermDerivative n a = ((Real.log ((n + 2) / (n + 1)) - 1 / (n + 1) : ℝ) : ℂ)
      + a / ((n + 1) * (n + 1 + a)) := by
    rw [logGammaTermDerivative]; push_cast; field_simp; ring
  have h2 : ‖a / (((n : ℂ) + 1) * (n + 1 + a))‖ ≤ R * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [norm_div, norm_mul, show ‖(n : ℂ) + 1‖ = n + 1 by
      exact_mod_cast Complex.norm_natCast (n + 1), div_eq_mul_one_div]
    have : ((n : ℝ) + 1) ^ 2 ≤ (n + 1) * ‖(n : ℂ) + 1 + a‖ := by rw [sq]; gcongr
    exact mul_le_mul hR (one_div_le_one_div_of_le (by positivity) this) (by positivity)
      ((norm_nonneg a).trans hR)
  rw [e, one_add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_real]
  exact hlog

theorem summable_one_div_succ_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

/-- Euler's product, in terms of the sum. -/
theorem exp_sum_logGammaTerm_mul_prod {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    exp (∑ n ∈ Finset.range N, logGammaTerm n a) * ∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1)) =
      exp (a * (Real.log (N + 1) : ℂ)) * N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hn : (N : ℂ) + 1 ≠ 0 := N.cast_add_one_ne_zero
    have h0 := natCast_add_one_add_ne_zero_of_re_pos ha N
    have e1 : 1 + a / ((N : ℂ) + 1) = (N + 1 + a) / (N + 1) := by field_simp
    have h1 : 1 + a / ((N : ℂ) + 1) ≠ 0 := by rw [e1]; exact div_ne_zero h0 hn
    have hl : Real.log (((N + 1 : ℕ) : ℝ) + 1) =
        Real.log (N + 1) + Real.log ((N + 2) / (N + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hT : exp (logGammaTerm N a) * (a + ((N : ℂ) + 1)) =
        exp (a * (Real.log ((N + 2) / (N + 1)) : ℂ)) * (N + 1) := by
      rw [logGammaTerm, exp_sub, exp_log h1, e1, add_comm a]
      field_simp
    rw [Finset.sum_range_succ, Finset.prod_range_succ, exp_add, hl, ofReal_add,
      mul_add a (Real.log (N + 1) : ℂ), exp_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (exp (logGammaTerm N a) * (a + ((N : ℂ) + 1))) * ih +
      (exp (a * (Real.log (N + 1) : ℂ)) * N.factorial) * hT

/-- The part of the right half-plane where the bounds are uniform. -/
noncomputable def rightHalfBall (R : ℝ) : Set ℂ := {a | 0 < a.re} ∩ Metric.ball 0 R

theorem isOpen_rightHalfBall (R : ℝ) : IsOpen (rightHalfBall R) := (isOpen_lt_re 0).inter Metric.isOpen_ball

theorem isPreconnected_rightHalfBall (R : ℝ) : IsPreconnected (rightHalfBall R) :=
  ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected

theorem norm_logGammaTermDerivative_le_of_mem_rightHalfBall {a : ℂ} {R : ℝ} (h : a ∈ rightHalfBall R) (n : ℕ) :
    ‖logGammaTermDerivative n a‖ ≤ (1 + R) * (1 / ((n : ℝ) + 1) ^ 2) :=
  norm_logGammaTermDerivative_le h.1 (mem_ball_zero_iff.1 h.2).le n

theorem logGammaTerm_one (n : ℕ) : logGammaTerm n 1 = 0 := by
  have h : (0 : ℝ) ≤ (n + 2) / (n + 1) := by positivity
  rw [logGammaTerm, one_mul, ofReal_log h, sub_eq_zero]
  congr 1
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  field_simp
  ring

theorem summable_and_hasDerivAt_tsum_logGammaTerm {a : ℂ} (ha : 0 < a.re) :
    (Summable fun n => logGammaTerm n a) ∧
      HasDerivAt (fun a => ∑' n, logGammaTerm n a) (∑' n, logGammaTermDerivative n a) a := by
  have h1 : (1 : ℂ) ∈ rightHalfBall (‖a‖ + 2) :=
    ⟨by simp, by rw [mem_ball_zero_iff, norm_one]; linarith [norm_nonneg a]⟩
  have h2 : a ∈ rightHalfBall (‖a‖ + 2) := ⟨ha, by rw [mem_ball_zero_iff]; linarith⟩
  have hs : Summable fun n => logGammaTerm n 1 := by simp [logGammaTerm_one, summable_zero]
  have hu := summable_one_div_succ_sq.mul_left (1 + (‖a‖ + 2))
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hu (isOpen_rightHalfBall _)
      (isPreconnected_rightHalfBall _) (fun n y hy => hasDerivAt_log_gamma_series_term hy.1 n)
      (fun n y hy => norm_logGammaTermDerivative_le_of_mem_rightHalfBall hy n) h1 hs h2,
    hasDerivAt_tsum_of_isPreconnected hu (isOpen_rightHalfBall _)
      (isPreconnected_rightHalfBall _) (fun n y hy => hasDerivAt_log_gamma_series_term hy.1 n)
      (fun n y hy => norm_logGammaTermDerivative_le_of_mem_rightHalfBall hy n) h1 hs h2⟩

/-- `a Γ(a) = exp Σ gammaTerm n a`. -/
theorem exp_tsum_logGammaTerm {a : ℂ} (ha : 0 < a.re) :
    exp (∑' n, logGammaTerm n a) = a * Gamma a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h1 : Tendsto (fun N => exp (∑ n ∈ Finset.range N, logGammaTerm n a)) atTop
      (𝓝 (exp (∑' n, logGammaTerm n a))) :=
    (continuous_exp.tendsto _).comp (summable_and_hasDerivAt_tsum_logGammaTerm ha).1.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => exp (a * ((Real.log (N + 1) - Real.log N : ℝ) : ℂ))) atTop
      (𝓝 1) := by
    have h' : Tendsto (fun x : ℝ => exp (a * (x : ℂ))) (𝓝 0) (𝓝 1) := by
      have : Continuous fun x : ℝ => exp (a * (x : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    exact h'.comp Real.tendsto_log_nat_add_one_sub_log
  have h3 := h2.mul ((GammaSeq_tendsto_Gamma a).const_mul a)
  rw [one_mul] at h3
  refine tendsto_nhds_unique (h1.congr' ?_) h3
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  have hP : ∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1)) ≠ 0 := Finset.prod_ne_zero_iff.2
    fun n _ => by rw [add_comm]; exact natCast_add_one_add_ne_zero_of_re_pos ha n
  have h := exp_sum_logGammaTerm_mul_prod ha N
  have hpow : (N : ℂ) ^ a = exp (a * (Real.log N : ℂ)) := by
    rw [cpow_def_of_ne_zero hN', ← natCast_log, mul_comm]
  have hprod : ∏ j ∈ Finset.range (N + 1), (a + (j : ℂ)) =
      (∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1))) * a := by
    rw [Finset.prod_range_succ']; simp
  have he := exp_ne_zero (a * (Real.log N : ℂ))
  rw [GammaSeq, hprod, hpow, ofReal_sub, mul_sub, exp_sub, ← mul_left_inj' hP, h]
  field_simp

theorem digamma_eq_tsum_logGammaTermDerivative {a : ℂ} (ha : 0 < a.re) :
    digamma a = ∑' n, logGammaTermDerivative n a - a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hr : ∀ m : ℕ, a ≠ -m := slitPlane_subset_gammaRegular (.inl ha)
  have hG := Gamma_ne_zero hr
  have h1 := (summable_and_hasDerivAt_tsum_logGammaTerm ha).2.cexp
  have h2 : HasDerivAt (fun a => a * Gamma a) (1 * Gamma a + a * deriv Gamma a) a :=
    (hasDerivAt_id' a).mul (differentiableAt_Gamma a hr).hasDerivAt
  have he : (fun a => exp (∑' n, logGammaTerm n a)) =ᶠ[𝓝 a] fun a => a * Gamma a :=
    Filter.mem_of_superset ((isOpen_lt_re 0).mem_nhds ha) fun b hb => exp_tsum_logGammaTerm hb
  have h3 := (h2.congr_of_eventuallyEq he).unique h1
  rw [exp_tsum_logGammaTerm ha] at h3
  rw [digamma_def, logDeriv_apply]
  field_simp
  linear_combination h3

theorem norm_succ_add_zpow_le {y : ℂ} (hy : 0 < y.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + y) ^ (-2 : ℤ)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hge : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + y‖ := le_trans
    (by simp only [add_re, natCast_re, one_re]; linarith) (re_le_norm ((n : ℂ) + 1 + y))
  rw [norm_zpow, zpow_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)

/-- The trigamma series. -/
theorem deriv_digamma_eq {a : ℂ} (ha : 0 < a.re) : deriv digamma a = hurwitzSeries 2 a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hd : HasDerivAt (fun y => ∑' n, logGammaTermDerivative n y) (∑' n : ℕ, ((n : ℂ) + 1 + a) ^ (-2 : ℤ)) a := by
    refine hasDerivAt_tsum_of_isPreconnected summable_one_div_succ_sq (isOpen_lt_re 0)
      (isPreconnected_lt_re 0) (fun n y hy => ?_) (fun n y hy => norm_succ_add_zpow_le hy n)
      (y₀ := a) ha ?_ ha
    · have h0 := natCast_add_one_add_ne_zero_of_re_pos hy n
      refine ((((hasDerivAt_id' y).const_add ((n : ℂ) + 1)).fun_inv h0).const_sub _).congr_deriv ?_
      rw [zpow_neg, neg_div, neg_neg, one_div]
      rfl
    · exact .of_norm_bounded (summable_one_div_succ_sq.mul_left (1 + ‖a‖)) fun n =>
        norm_logGammaTermDerivative_le ha le_rfl n
  have he : digamma =ᶠ[𝓝 a] fun y => ∑' n, logGammaTermDerivative n y - y⁻¹ :=
    Filter.mem_of_superset ((isOpen_lt_re 0).mem_nhds ha) fun b hb => digamma_eq_tsum_logGammaTermDerivative hb
  have hp : ∀ z : ℂ, z ^ (-2 : ℂ) = z ^ (-2 : ℤ) := fun z => by
    rw [← cpow_intCast]; norm_num
  rw [he.deriv_eq, (hd.fun_sub (hasDerivAt_inv ha0)).deriv, hurwitzSeries]
  simp only [hp]
  rw [Summable.tsum_eq_zero_add (f := fun n : ℕ => ((n : ℂ) + a) ^ (-2 : ℤ))]
  · push_cast
    rw [zero_add, sub_neg_eq_add, add_comm, zpow_neg]
    rfl
  · refine (summable_nat_add_iff 1).1 (.of_norm_bounded summable_one_div_succ_sq fun n => ?_)
    push_cast
    exact norm_succ_add_zpow_le ha n

/-- `ζ(2, a) = ψ⁽¹⁾(a)`. -/
theorem hurwitzZetaContinuation_two {a : ℂ} (ha : 0 < a.re) : hurwitzZetaContinuation 2 a = complexPolyGamma 1 a := by
  have h := complexPolyGamma_natCast 1 a
  rw [Nat.cast_one, iteratedDeriv_one, deriv_digamma_eq ha] at h
  rw [hurwitzZetaContinuation, hurwitzZetaRecursionDepth_eq_zero (by norm_num), h]
  rfl

/-! ### Over ℝ -/

/-- `ζ(s, x)` for real `s` and `x > 0`. -/
noncomputable def realHurwitzZeta (s x : ℝ) : ℝ := (hurwitzZetaContinuation s x).re

theorem riemannZeta_ofReal_im (s : ℝ) : (riemannZeta s).im = 0 := by
  rw [← conj_eq_iff_im, ← riemannZeta_conj, conj_ofReal]

theorem hurwitzZetaRecursion_ofReal_im (k : ℕ) {s x : ℝ} (hx : 0 < x) : (hurwitzZetaRecursion k s x).im = 0 := by
  induction k generalizing s x with
  | zero =>
    have h : ∀ n : ℕ, ((n : ℂ) + x) ^ (-(s : ℂ)) = (((n + x : ℝ) ^ (-s) : ℝ) : ℂ) := fun n => by
      rw [ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hurwitzZetaRecursion, hurwitzSeries, tsum_congr h, ← ofReal_tsum, ofReal_im]
  | succ k ih =>
    rw [hurwitzZetaRecursion]
    split_ifs with h0
    · simp
    · have h1 : ∀ y : ℝ, 0 < y → (hurwitzZetaRecursion k ((s : ℂ) + 1) y).im = 0 := fun y hy => by
        have := ih (s := s + 1) hy
        push_cast at this
        exact this
      rw [sub_im, riemannZeta_ofReal_im, im_ofReal_mul, im_primitive_shifted_eq_zero_of_pos h1 hx, mul_zero, sub_zero]

/-- The complex function extends the real one. -/
theorem hurwitzZetaContinuation_ofReal {s x : ℝ} (hx : 0 < x) : hurwitzZetaContinuation s x = realHurwitzZeta s x :=
  Complex.ext rfl (by rw [ofReal_im]; exact hurwitzZetaRecursion_ofReal_im _ hx)

theorem hasDerivAt_realHurwitzZeta {s x : ℝ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hx : 0 < x) :
    HasDerivAt (realHurwitzZeta s) (-s * realHurwitzZeta (s + 1) x) x := by
  have h := (hasDerivAt_hurwitz (s := s) (a := x) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by simpa using hx)).real_of_complex
  refine h.congr_deriv ?_
  rw [← ofReal_neg, re_ofReal_mul, realHurwitzZeta]
  push_cast
  rfl

/-- `ζ(2, x) = ψ⁽¹⁾(x)` over ℝ. -/
theorem realHurwitzZeta_two {x : ℝ} (hx : 0 < x) : realHurwitzZeta 2 x = realPolyGamma 1 x := by
  have h := hurwitzZetaContinuation_two (a := x) (by simpa using hx)
  rw [realHurwitzZeta, realPolyGamma, ofReal_ofNat, ofReal_one, h]

end OSR.Toolkit
