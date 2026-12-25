module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.ExcludedPoints

@[expose] public section

/-! # The amplitude `arcsin √((c + d)(a + b k)/((a + b)(c + d k)))`, over ℝ

RUBI's rules for `1/(√(a + b k) √(c + d k))` and its relatives, with `k = sin`, `csc`, or `sec` of
`e + f x`, have results
`T/C · E(arcsin w | m)` with `w² = (c + d)(a + b k)/((a + b)(c + d k))` and
`T = (c + d k) √R₁ √R₂`, where `R₁ = 1 - w²` and `R₂ = 1 - m w²`.  `T²` is a constant multiple of
`1 - k²`, so `T/C` is locally constant where `C = cos` (or `cot`, `tan`) is not `0`. -/

namespace OSR.Toolkit

open OSR.Heads Filter Topology

/-- The zeros of `cos (e + f x)` are isolated. -/
theorem eventually_cos_linear_ne_zero (e : ℝ) {f : ℝ} (hf : f ≠ 0) (t : ℝ) :
    ∀ᶠ v in 𝓝[≠] t, Real.cos (e + f * v) ≠ 0 := by
  have du : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  refine eventually_ne_zero_of_hasDerivAt du.cos fun h0 h1 => ?_
  have := Real.sin_sq_add_cos_sq (e + f * t)
  rw [h0, neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hf)] at this
  norm_num at this

/-- The zeros of `sin (e + f x)` are isolated. -/
theorem eventually_sin_linear_ne_zero (e : ℝ) {f : ℝ} (hf : f ≠ 0) (t : ℝ) :
    ∀ᶠ v in 𝓝[≠] t, Real.sin (e + f * v) ≠ 0 := by
  have du : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  refine eventually_ne_zero_of_hasDerivAt du.sin fun h0 h1 => ?_
  have := Real.sin_sq_add_cos_sq (e + f * t)
  rw [h0, (mul_eq_zero.1 h1).resolve_right hf] at this
  norm_num at this

/-- `T/C` is locally constant if `T ≥ 0`, `T² = M C²`, and `C` is continuous and not `0`. -/
theorem eventually_div_eq_of_sq_eq_mul_sq {T C : ℝ → ℝ} {M t : ℝ} (hC : ContinuousAt C t) (h0 : C t ≠ 0)
    (hT : ∀ᶠ v in 𝓝 t, 0 ≤ T v ∧ T v ^ 2 = M * C v ^ 2) :
    ∀ᶠ v in 𝓝 t, T v * (C v)⁻¹ = T t * (C t)⁻¹ := by
  have key : ∀ v, C v ≠ 0 → 0 ≤ T v → T v ^ 2 = M * C v ^ 2 → T v * |C v|⁻¹ = √M := by
    intro v h1 h2 h3
    have h4 := abs_pos.2 h1
    have : T v = √M * |C v| := by
      rw [← Real.sqrt_sq h2, h3, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [this]; field_simp
  have ht := hT.self_of_nhds
  rcases lt_or_gt_of_ne h0 with hn | hp
  · filter_upwards [hT, hC.eventually_lt_const hn] with v hv hv'
    have h1 := key v hv'.ne hv.1 hv.2
    have h2 := key t h0 ht.1 ht.2
    rw [abs_of_neg hv'] at h1
    rw [abs_of_neg hn] at h2
    rw [← h2, inv_neg, inv_neg] at h1
    linarith
  · filter_upwards [hT, hC.eventually_const_lt hp] with v hv hv'
    have h1 := key v hv'.ne' hv.1 hv.2
    have h2 := key t h0 ht.1 ht.2
    rw [abs_of_pos hv'] at h1
    rw [abs_of_pos hp] at h2
    rw [h1, h2]

/-- The side conditions at one point: `w` and the two radicands are positive. -/
structure RatioIsAdmissible (a b c d k : ℝ) : Prop where
  rho : 0 < (c + d) * (a + b)⁻¹
  P : 0 < a + b * k
  Q : 0 < c + d * k
  r1 : 0 < (b * c + -(a * d)) * (1 + -k) * ((c + d * k)⁻¹ * (a + b)⁻¹)
  r2 : 0 < -((b * c + -(a * d)) * (1 + k) * ((c + d * k)⁻¹ * (a + -b)⁻¹))

/-- The first radicand, `1 - w²`. -/
noncomputable def firstEllipticRadicandValue (a b c d k : ℝ) : ℝ :=
  (b * c + -(a * d)) * (1 + -k) * ((c + d * k)⁻¹ * (a + b)⁻¹)

/-- The second radicand, `1 - m w²`. -/
noncomputable def secondEllipticRadicandValue (a b c d k : ℝ) : ℝ :=
  -((b * c + -(a * d)) * (1 + k) * ((c + d * k)⁻¹ * (a + -b)⁻¹))

/-- The sine of the amplitude. -/
noncomputable def sineOfEllipticAmplitude (a b c d k : ℝ) : ℝ :=
  √((c + d) * (a + b)⁻¹) * √(a + b * k) * (√(c + d * k))⁻¹

/-- The parameter. -/
noncomputable def ellipticParameterOfRatio (a b c d : ℝ) : ℝ := (a + b) * (c + -d) * ((a + -b) * (c + d))⁻¹

/-- The algebraic factor. -/
noncomputable def ellipticRatioAlgebraicFactor (a b c d k : ℝ) : ℝ :=
  (c + d * k) * (√(firstEllipticRadicandValue a b c d k) * √(secondEllipticRadicandValue a b c d k))

namespace RatioIsAdmissible

variable {a b c d k : ℝ}

theorem add_ne_zero_of_numerator (h : RatioIsAdmissible a b c d k) : a + b ≠ 0 := fun h0 => by
  have := h.rho; rw [h0] at this; simp at this

theorem cd (h : RatioIsAdmissible a b c d k) : c + d ≠ 0 := fun h0 => by
  have := h.rho; rw [h0] at this; simp at this

theorem sub_ne_zero_of_numerator (h : RatioIsAdmissible a b c d k) : a + -b ≠ 0 := fun h0 => by
  have := h.r2; rw [h0] at this; simp at this

theorem sineOfEllipticAmplitude_sq (h : RatioIsAdmissible a b c d k) :
    sineOfEllipticAmplitude a b c d k ^ 2 = (c + d) * (a + b * k) / ((a + b) * (c + d * k)) := by
  have := h.P; have := h.Q; have := h.add_ne_zero_of_numerator
  rw [sineOfEllipticAmplitude, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h.rho.le, Real.sq_sqrt h.P.le,
    Real.sq_sqrt h.Q.le]
  field_simp

theorem one_sub (h : RatioIsAdmissible a b c d k) : 1 - sineOfEllipticAmplitude a b c d k ^ 2 = firstEllipticRadicandValue a b c d k := by
  have := h.Q; have := h.add_ne_zero_of_numerator
  rw [h.sineOfEllipticAmplitude_sq, firstEllipticRadicandValue]; field_simp; ring

theorem one_sub_ellipticParameterOfRatio_mul_sq (h : RatioIsAdmissible a b c d k) :
    1 - ellipticParameterOfRatio a b c d * sineOfEllipticAmplitude a b c d k ^ 2 = secondEllipticRadicandValue a b c d k := by
  have := h.Q; have := h.add_ne_zero_of_numerator; have := h.sub_ne_zero_of_numerator; have := h.cd
  rw [h.sineOfEllipticAmplitude_sq, secondEllipticRadicandValue, ellipticParameterOfRatio]
  generalize hS : a + b = S at *
  generalize hD : a + -b = D at *
  generalize hU : c + d = U at *
  field_simp
  rw [← hD]; ring

theorem sineOfEllipticAmplitude_mem_Icc (h : RatioIsAdmissible a b c d k) : -1 ≤ sineOfEllipticAmplitude a b c d k ∧ sineOfEllipticAmplitude a b c d k ≤ 1 :=
  neg_one_le_and_le_one_of_sq_eq rfl (h.one_sub ▸ h.r1.le)

theorem sin_arcsin_sineOfEllipticAmplitude_sq (h : RatioIsAdmissible a b c d k) :
    Real.sin (Real.arcsin (sineOfEllipticAmplitude a b c d k)) ^ 2 = sineOfEllipticAmplitude a b c d k ^ 2 := by
  rw [Real.sin_arcsin h.sineOfEllipticAmplitude_mem_Icc.1 h.sineOfEllipticAmplitude_mem_Icc.2]

theorem dom (h : RatioIsAdmissible a b c d k) :
    RealEllipticDomain (Real.arcsin (sineOfEllipticAmplitude a b c d k)) (ellipticParameterOfRatio a b c d) :=
  realEllipticDomain_arcsin h.sineOfEllipticAmplitude_mem_Icc.1 h.sineOfEllipticAmplitude_mem_Icc.2 (h.one_sub_ellipticParameterOfRatio_mul_sq ▸ h.r2)

theorem realEllipticEDomain (h : RatioIsAdmissible a b c d k) :
    RealEllipticEDomain (Real.arcsin (sineOfEllipticAmplitude a b c d k)) (ellipticParameterOfRatio a b c d) := .inr h.dom

theorem abs_lt (h : RatioIsAdmissible a b c d k) : |Real.arcsin (sineOfEllipticAmplitude a b c d k)| < Real.pi / 2 := by
  have h1 : |sineOfEllipticAmplitude a b c d k| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by
    have := h.one_sub; have := h.r1; rw [← firstEllipticRadicandValue] at this; linarith)
  rw [_root_.abs_lt, ← Real.arcsin_neg_one, ← Real.arcsin_one]
  · obtain ⟨h2, h3⟩ := _root_.abs_lt.1 h1
    constructor
    · rw [Real.arcsin_neg_one, neg_lt_iff_pos_add]
      have := Real.neg_pi_div_two_lt_arcsin.2 h2; linarith
    · rw [Real.arcsin_one]; exact Real.arcsin_lt_pi_div_two.2 h3

theorem ellipticRatioAlgebraicFactor_nonneg_and_sq (h : RatioIsAdmissible a b c d k) : 0 ≤ ellipticRatioAlgebraicFactor a b c d k ∧
    ellipticRatioAlgebraicFactor a b c d k ^ 2 = (b * c + -(a * d)) ^ 2 * (-((a + b) * (a + -b))⁻¹) * (1 - k ^ 2) := by
  have h1 := h.r1; have h2 := h.r2; rw [← firstEllipticRadicandValue] at h1; rw [← secondEllipticRadicandValue] at h2
  have := h.Q; have := h.add_ne_zero_of_numerator; have := h.sub_ne_zero_of_numerator
  refine ⟨by unfold ellipticRatioAlgebraicFactor; positivity, ?_⟩
  rw [ellipticRatioAlgebraicFactor, mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, firstEllipticRadicandValue, secondEllipticRadicandValue, mul_inv]
  field_simp; ring

theorem ellipticRatioAlgebraicFactor_pos (h : RatioIsAdmissible a b c d k) : 0 < ellipticRatioAlgebraicFactor a b c d k := by
  have h1 := h.r1; have h2 := h.r2; rw [← firstEllipticRadicandValue] at h1; rw [← secondEllipticRadicandValue] at h2
  have := h.Q
  unfold ellipticRatioAlgebraicFactor; positivity

end RatioIsAdmissible

section deriv

variable {a b c d t k' ε : ℝ} {k C : ℝ → ℝ}

theorem hasDerivAt_sineOfEllipticAmplitude (h : RatioIsAdmissible a b c d (k t)) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun v => sineOfEllipticAmplitude a b c d (k v))
      (sineOfEllipticAmplitude a b c d (k t) * k' * (b * c + -(a * d)) /
        (2 * (a + b * k t) * (c + d * k t))) t := by
  have hP := h.P; have hQ := h.Q
  have q1 := Real.sq_sqrt hP.le
  have q2 := Real.sq_sqrt hQ.le
  have r1 := Real.sqrt_pos.2 hP
  have r2 := Real.sqrt_pos.2 hQ
  unfold sineOfEllipticAmplitude
  refine (((((hk.const_mul b).const_add a).sqrt hP.ne').const_mul _).fun_mul
    ((((hk.const_mul d).const_add c).sqrt hQ.ne').fun_inv r2.ne')).congr_deriv ?_
  generalize √((c + d) * (a + b)⁻¹) = Z
  generalize √(a + b * k t) = X at *
  generalize √(c + d * k t) = Y at *
  rw [← q1, ← q2]
  field_simp
  linear_combination (-(d * Z * k')) * q1 + b * Z * k' * q2

/-- `T/C` times an incomplete elliptic integral `G` of the amplitude, with `G' = g`. -/
theorem hasDerivAt_const_mul_div_sqrt_quartic {G : ℝ → ℝ} {g : ℝ} (hk : HasDerivAt k k' t) (hC : ContinuousAt C t)
    (C0 : C t ≠ 0) (hkC : ∀ v, C v ≠ 0 → C v ^ 2 = ε * (1 - k v ^ 2)) (hε : ε ^ 2 = 1)
    (h : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (k v))
    (hG : HasDerivAt G g (Real.arcsin (sineOfEllipticAmplitude a b c d (k t)))) :
    HasDerivAt (fun v => ellipticRatioAlgebraicFactor a b c d (k v) * (C v)⁻¹ *
        G (Real.arcsin (sineOfEllipticAmplitude a b c d (k v))))
      (√(secondEllipticRadicandValue a b c d (k t)) * g * (sineOfEllipticAmplitude a b c d (k t) * k' * (b * c + -(a * d)) /
        (2 * (a + b * k t) * C t))) t := by
  have ht := h.self_of_nhds
  have h1 := ht.r1; have h2 := ht.r2; rw [← firstEllipticRadicandValue] at h1; rw [← secondEllipticRadicandValue] at h2
  have hP := ht.P; have hQ := ht.Q
  have r1 := Real.sqrt_pos.2 h1
  have e := eventually_div_eq_of_sq_eq_mul_sq (T := fun v => ellipticRatioAlgebraicFactor a b c d (k v))
    (M := (b * c + -(a * d)) ^ 2 * (-((a + b) * (a + -b))⁻¹) * ε) hC C0 (by
      filter_upwards [h, hC.eventually_ne C0] with v hv hv'
      refine ⟨hv.ellipticRatioAlgebraicFactor_nonneg_and_sq.1, hv.ellipticRatioAlgebraicFactor_nonneg_and_sq.2.trans ?_⟩
      rw [hkC v hv']
      linear_combination (-((b * c + -(a * d)) ^ 2 * (-((a + b) * (a + -b))⁻¹) *
        (1 - k v ^ 2))) * hε)
  have da := hasDerivAt_arcsin_of_sq (w := fun v => sineOfEllipticAmplitude a b c d (k v))
    (hasDerivAt_sineOfEllipticAmplitude ht hk) rfl (by rw [ht.one_sub]; exact h1)
  refine (((HasDerivAt.comp (h := fun v => Real.arcsin (sineOfEllipticAmplitude a b c d (k v))) (h₂ := G) t hG
    da).const_mul (ellipticRatioAlgebraicFactor a b c d (k t) * (C t)⁻¹)).congr_of_eventuallyEq
    (e.mono fun v hv => by dsimp only at hv ⊢; rw [hv]; rfl)).congr_deriv ?_
  rw [ht.one_sub, ellipticRatioAlgebraicFactor]
  field_simp

variable (hk : HasDerivAt k k' t) (hC : ContinuousAt C t) (C0 : C t ≠ 0)
  (hkC : ∀ v, C v ≠ 0 → C v ^ 2 = ε * (1 - k v ^ 2)) (hε : ε ^ 2 = 1)
  (h : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (k v))
include hk hC C0 hkC hε h

theorem hasDerivAt_ellipticF_of_ratio : HasDerivAt (fun v => ellipticRatioAlgebraicFactor a b c d (k v) * (C v)⁻¹ *
      realEllipticF (Real.arcsin (sineOfEllipticAmplitude a b c d (k v))) (ellipticParameterOfRatio a b c d))
    (sineOfEllipticAmplitude a b c d (k t) * k' * (b * c + -(a * d)) / (2 * (a + b * k t) * C t)) t := by
  have ht := h.self_of_nhds
  have h2 := ht.r2; rw [← secondEllipticRadicandValue] at h2
  have r2 := Real.sqrt_pos.2 h2
  refine (hasDerivAt_const_mul_div_sqrt_quartic hk hC C0 hkC hε h
    (hasDerivAt_realEllipticF ht.dom)).congr_deriv ?_
  rw [ht.sin_arcsin_sineOfEllipticAmplitude_sq, ht.one_sub_ellipticParameterOfRatio_mul_sq]
  rw [mul_inv_cancel₀ r2.ne', one_mul]

theorem hasDerivAt_ellipticE_of_ratio : HasDerivAt (fun v => ellipticRatioAlgebraicFactor a b c d (k v) * (C v)⁻¹ *
      realEllipticE (Real.arcsin (sineOfEllipticAmplitude a b c d (k v))) (ellipticParameterOfRatio a b c d))
    (secondEllipticRadicandValue a b c d (k t) * (sineOfEllipticAmplitude a b c d (k t) * k' * (b * c + -(a * d)) /
      (2 * (a + b * k t) * C t))) t := by
  have ht := h.self_of_nhds
  have h2 := ht.r2; rw [← secondEllipticRadicandValue] at h2
  refine (hasDerivAt_const_mul_div_sqrt_quartic hk hC C0 hkC hε h
    (hasDerivAt_realEllipticE _ (ellipticParameterOfRatio a b c d))).congr_deriv ?_
  rw [ht.sin_arcsin_sineOfEllipticAmplitude_sq, ht.one_sub_ellipticParameterOfRatio_mul_sq, Real.mul_self_sqrt h2.le]

theorem hasDerivAt_ellipticPi_of_ratio {n N : ℝ} (hN : 1 - n * sineOfEllipticAmplitude a b c d (k t) ^ 2 = N) (N0 : N ≠ 0) :
    HasDerivAt (fun v => ellipticRatioAlgebraicFactor a b c d (k v) * (C v)⁻¹ *
      realEllipticPi n (Real.arcsin (sineOfEllipticAmplitude a b c d (k v))) (ellipticParameterOfRatio a b c d))
    (N⁻¹ * (sineOfEllipticAmplitude a b c d (k t) * k' * (b * c + -(a * d)) / (2 * (a + b * k t) * C t))) t := by
  have ht := h.self_of_nhds
  have h2 := ht.r2; rw [← secondEllipticRadicandValue] at h2
  have r2 := Real.sqrt_pos.2 h2
  have hd : RealEllipticPiDomain n (Real.arcsin (sineOfEllipticAmplitude a b c d (k t))) (ellipticParameterOfRatio a b c d) :=
    ⟨ht.dom, by rw [ht.sin_arcsin_sineOfEllipticAmplitude_sq, hN]; exact N0, fun _ => ht.abs_lt⟩
  refine (hasDerivAt_const_mul_div_sqrt_quartic hk hC C0 hkC hε h (hasDerivAt_realEllipticPi hd)).congr_deriv ?_
  rw [ht.sin_arcsin_sineOfEllipticAmplitude_sq, ht.one_sub_ellipticParameterOfRatio_mul_sq, hN]
  simp only [mul_inv]
  field_simp

end deriv

/-- `assumption`, first without unfolding. -/
macro "hyp" : tactic => `(tactic| first | with_reducible assumption | assumption)

section args

variable {a b c d k e f t : ℝ}

theorem RatioIsAdmissible.of_sq_lt_one (hP : 0 < a + b * k) (hQ : 0 < c + d * k) (hk : k ^ 2 < 1)
    (hr : 0 < (c + d) * (a + b)⁻¹) (h1 : 0 < (b * c + -(a * d)) * (a + b)⁻¹)
    (h2 : (b * c + -(a * d)) * (a + -b)⁻¹ < 0) : RatioIsAdmissible a b c d k := by
  obtain ⟨k1, k2⟩ := _root_.abs_lt.1 ((sq_lt_one_iff_abs_lt_one k).1 hk)
  refine ⟨hr, hP, hQ, ?_, ?_⟩
  · have := mul_pos h1 (mul_pos (by linarith : 0 < 1 + -k) (inv_pos.2 hQ))
    rwa [show (b * c + -(a * d)) * (1 + -k) * ((c + d * k)⁻¹ * (a + b)⁻¹) =
      (b * c + -(a * d)) * (a + b)⁻¹ * ((1 + -k) * (c + d * k)⁻¹) by ring]
  · have := mul_pos (neg_pos.2 h2) (mul_pos (by linarith : 0 < 1 + k) (inv_pos.2 hQ))
    rwa [show -((b * c + -(a * d)) * (1 + k) * ((c + d * k)⁻¹ * (a + -b)⁻¹)) =
      -((b * c + -(a * d)) * (a + -b)⁻¹) * ((1 + k) * (c + d * k)⁻¹) by ring]

theorem RatioIsAdmissible.of_one_lt_sq (hP : 0 < a + b * k) (hQ : 0 < c + d * k) (hk : 1 < k ^ 2)
    (ha : 0 < a) (hab : b ^ 2 < a ^ 2) (hd : 0 < d) (hcd : c ^ 2 < d ^ 2) :
    RatioIsAdmissible a b c d k := by
  obtain ⟨b1, b2⟩ := _root_.abs_lt.1 ((sq_lt_sq.1 hab).trans_eq (abs_of_pos ha))
  obtain ⟨c1, c2⟩ := _root_.abs_lt.1 ((sq_lt_sq.1 hcd).trans_eq (abs_of_pos hd))
  have k1 : -1 < k := by
    by_contra h
    nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ -1 - k)]
  have k2 : 1 < k := by nlinarith
  have hn : 0 < -(b * c + -(a * d)) := by
    have h1 := mul_pos (by linarith : 0 < a - b) (by linarith : 0 < d + c)
    have h2 := mul_pos (by linarith : 0 < a + b) (by linarith : 0 < d - c)
    linarith
  have s1 : 0 < a + b := by linarith
  have s2 : 0 < a + -b := by linarith
  refine ⟨mul_pos (by linarith) (inv_pos.2 s1), hP, hQ, ?_, ?_⟩
  · have : 0 < k - 1 := by linarith
    rw [show (b * c + -(a * d)) * (1 + -k) * ((c + d * k)⁻¹ * (a + b)⁻¹) =
      -(b * c + -(a * d)) * (k - 1) * ((c + d * k)⁻¹ * (a + b)⁻¹) by ring]
    positivity
  · have : 0 < 1 + k := by linarith
    rw [show -((b * c + -(a * d)) * (1 + k) * ((c + d * k)⁻¹ * (a + -b)⁻¹)) =
      -(b * c + -(a * d)) * (1 + k) * ((c + d * k)⁻¹ * (a + -b)⁻¹) by ring]
    positivity

/-- A linear function of `k`, not negative near a point where `k' ≠ 0`, is positive there. -/
theorem eventually_linear_pos_of_eventually_nonneg {k k' : ℝ → ℝ} (hb : b ≠ 0) (hk : ∀ᶠ v in 𝓝 t, HasDerivAt k (k' v) v ∧ k' v ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * k v) : ∀ᶠ v in 𝓝 t, 0 < a + b * k v := by
  filter_upwards [hk, h.eventually_nhds] with v h1 h2
  exact pos_of_eventually_nonneg_of_hasDerivAt_ne_zero (f := fun v => a + b * k v) ((h1.1.const_mul b).const_add a)
    (mul_ne_zero hb h1.2) h2

/-- `(1 + k)/√R₂` in terms of `√R₂`. -/
theorem RatioIsAdmissible.one_add_div_sqrt_secondEllipticRadicandValue (h : RatioIsAdmissible a b c d k) (hn : b * c + -(a * d) ≠ 0) :
    (1 + k) * (√(secondEllipticRadicandValue a b c d k))⁻¹ =
      -(√(secondEllipticRadicandValue a b c d k) * (c + d * k) * (a + -b) * (b * c + -(a * d))⁻¹) := by
  have h2 := h.r2; rw [← secondEllipticRadicandValue] at h2
  have hQ0 := h.Q.ne'; have := h.sub_ne_zero_of_numerator
  have r2 := Real.sqrt_pos.2 h2
  have q := Real.sq_sqrt h2.le
  field_simp
  rw [q, secondEllipticRadicandValue]
  generalize hQ : c + d * k = Q at *
  field_simp
  rw [← hQ]; ring

theorem sin_sq_lt_one_of_cos_ne_zero (h : Real.cos t ≠ 0) : Real.sin t ^ 2 < 1 := by
  have := Real.sin_sq_add_cos_sq t; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith

theorem hasDerivAt_const_add_mul_id : HasDerivAt (fun v => e + f * v) f t := by
  simpa using ((hasDerivAt_id t).const_mul f).const_add e

theorem sin_ne_zero_and_cos_ne_zero_of_cot (h : Real.cot t ≠ 0) : Real.sin t ≠ 0 ∧ Real.cos t ≠ 0 := by
  rw [Real.cot_eq_cos_div_sin] at h
  exact ⟨fun h0 => h (by rw [h0, div_zero]), fun h0 => h (by rw [h0, zero_div])⟩

theorem cot_ne (h : Real.sin t ≠ 0) (h' : Real.cos t ≠ 0) : Real.cot t ≠ 0 := by
  rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero h' h

theorem sin_ne_zero_and_cos_ne_zero_of_tan (h : Real.tan t ≠ 0) : Real.sin t ≠ 0 ∧ Real.cos t ≠ 0 := by
  rw [Real.tan_eq_sin_div_cos] at h
  exact ⟨fun h0 => h (by rw [h0, zero_div]), fun h0 => h (by rw [h0, div_zero])⟩

theorem tan_ne (h : Real.sin t ≠ 0) (h' : Real.cos t ≠ 0) : Real.tan t ≠ 0 := by
  rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero h h'

theorem hasDerivAt_csc_of_linear (h : Real.sin (e + f * t) ≠ 0) : HasDerivAt (fun v => RealFunctions.csc (e + f * v))
    (-(RealFunctions.csc (e + f * t) * Real.cot (e + f * t) * f)) t := by
  refine (((hasDerivAt_const_add_mul_id (e := e) (f := f) (t := t)).sin.fun_inv h).congr_of_eventuallyEq
    (.of_forall fun v => one_div _)).congr_deriv ?_
  rw [RealFunctions.csc, Real.cot_eq_cos_div_sin]; field_simp

theorem hasDerivAt_sec_of_linear (h : Real.cos (e + f * t) ≠ 0) : HasDerivAt (fun v => RealFunctions.sec (e + f * v))
    (RealFunctions.sec (e + f * t) * Real.tan (e + f * t) * f) t := by
  refine (((hasDerivAt_const_add_mul_id (e := e) (f := f) (t := t)).cos.fun_inv h).congr_of_eventuallyEq
    (.of_forall fun v => one_div _)).congr_deriv ?_
  rw [RealFunctions.sec, Real.tan_eq_sin_div_cos]; field_simp

theorem continuousAt_cot_linear (h : Real.sin (e + f * t) ≠ 0) :
    ContinuousAt (fun v => Real.cot (e + f * v)) t := by
  simp only [Real.cot_eq_cos_div_sin]
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

theorem continuousAt_tan_linear (h : Real.cos (e + f * t) ≠ 0) :
    ContinuousAt (fun v => Real.tan (e + f * v)) t := by
  simp only [Real.tan_eq_sin_div_cos]
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

theorem cot_sq_eq_neg_one_sub_csc_sq (h : Real.cot t ≠ 0) : Real.cot t ^ 2 = -1 * (1 - RealFunctions.csc t ^ 2) := by
  have h1 := (sin_ne_zero_and_cos_ne_zero_of_cot h).1
  rw [Real.cot_eq_cos_div_sin, RealFunctions.csc]; field_simp
  linear_combination Real.sin_sq_add_cos_sq t

theorem tan_sq_eq_neg_one_sub_sec_sq (h : Real.tan t ≠ 0) : Real.tan t ^ 2 = -1 * (1 - RealFunctions.sec t ^ 2) := by
  have h1 := (sin_ne_zero_and_cos_ne_zero_of_tan h).2
  rw [Real.tan_eq_sin_div_cos, RealFunctions.sec]; field_simp
  linear_combination Real.sin_sq_add_cos_sq t

theorem one_lt_csc_sq_of_cot_ne_zero (h : Real.cot t ≠ 0) : 1 < RealFunctions.csc t ^ 2 := by
  have := cot_sq_eq_neg_one_sub_csc_sq h; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith

theorem one_lt_sec_sq_of_tan_ne_zero (h : Real.tan t ≠ 0) : 1 < RealFunctions.sec t ^ 2 := by
  have := tan_sq_eq_neg_one_sub_sec_sq h; have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; linarith

theorem csc_ne_zero_of_sin_ne_zero (h : Real.sin t ≠ 0) : RealFunctions.csc t ≠ 0 := one_div_ne_zero h

theorem sec_ne (h : Real.cos t ≠ 0) : RealFunctions.sec t ≠ 0 := one_div_ne_zero h

end args

end OSR.Toolkit
