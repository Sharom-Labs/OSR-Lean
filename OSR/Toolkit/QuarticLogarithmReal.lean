module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import OSR.Toolkit.QuarticLogarithmAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section

/-! # The real logarithm and the two arctangent charts of the normalized quartic -/

namespace OSR.Toolkit

open Filter Set Topology

/-- On the positive leading-coefficient real chart, the logarithm works
at every point of the integrand's domain after removing the apparent pole. -/
theorem hasDerivAt_quartic_log_real {x : ℝ} (hQ : 0 < quarticLogQ x) :
    HasDerivAt (fun t => Real.log |quarticLogA t + quarticLogB t * Real.sqrt (quarticLogQ t)| / 8)
      (x / Real.sqrt (quarticLogQ x)) x := by
  let S := Real.sqrt (quarticLogQ x)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hS2 : S ^ 2 = quarticLogQ x := Real.sq_sqrt hQ.le
  have hF : quarticLogA x + quarticLogB x * S ≠ 0 := by
    intro h
    have hm := quartic_log_norm (K := ℝ) x
    rw [← hS2, show quarticLogA x ^ 2 - S ^ 2 * quarticLogB x ^ 2 =
      (quarticLogA x + quarticLogB x * S) * (quarticLogA x - quarticLogB x * S) by ring, h,
      zero_mul] at hm
    norm_num at hm
  have dS := (deriv_quartic_logQ x).sqrt hQ.ne'
  have dF := (deriv_quartic_logA x).fun_add ((deriv_quartic_logB x).fun_mul dS)
  have dF' : HasDerivAt (fun t => quarticLogA t + quarticLogB t * Real.sqrt (quarticLogQ t))
      (8 * x / S * (quarticLogA x + quarticLogB x * S)) x := by
    refine dF.congr_deriv ?_
    change 8 * x * quarticLogB x +
      (quarticLogB' x * S + quarticLogB x * (quarticLogQ' x / (2 * S))) = _
    field_simp [hS]
    rw [hS2]
    linear_combination quartic_log_differential (K := ℝ) x
  have dlog := dF'.log hF
  have d := dlog.div_const 8
  refine (d.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · rw [Real.log_abs]
  · change (8 * x / S * (quarticLogA x + quarticLogB x * S)) / (quarticLogA x + quarticLogB x * S) / 8 = x / S
    generalize quarticLogA x + quarticLogB x * S = F at hF ⊢
    field_simp [hS, hF]

private theorem quartic_log_bernstein_left_bound {x : ℝ} (ha : (-4) ≤ x) (hb : x ≤ (-15/4)) :
    0 < quarticLogB x := by
  have hl : 0 ≤ (x - (-4)) := by linarith
  have hr : 0 ≤ ((-15/4) - x) := by linarith
  have eqn : quarticLogB x = (
        (1917) * (x - (-4)) ^ 0 * ((-15/4) - x) ^ 6 +
        (10044) * (x - (-4)) ^ 1 * ((-15/4) - x) ^ 5 +
        (347787/16) * (x - (-4)) ^ 2 * ((-15/4) - x) ^ 4 +
        (99297/4) * (x - (-4)) ^ 3 * ((-15/4) - x) ^ 3 +
        (4029087/256) * (x - (-4)) ^ 4 * ((-15/4) - x) ^ 2 +
        (167463/32) * (x - (-4)) ^ 5 * ((-15/4) - x) ^ 1 +
        (2904721/4096) * (x - (-4)) ^ 6 * ((-15/4) - x) ^ 0) / ((1/4 : ℝ) ^ 6) := by
    unfold quarticLogB
    ring
  rw [eqn]
  apply div_pos _ (by positivity)
  rcases ha.eq_or_lt with ha' | ha'
  · subst x
    norm_num
  · have hl' : 0 < (x - (-4)) := by linarith
    positivity

private theorem quartic_log_bernstein_left_inner {x : ℝ} (ha : (-15/4) ≤ x) (hb : x ≤ (-3)) :
    0 < -quarticLogA x := by
  have hl : 0 ≤ (x - (-15/4)) := by linarith
  have hr : 0 ≤ ((-3) - x) := by linarith
  have eqn : -quarticLogA x = (
        (644613439/65536) * (x - (-15/4)) ^ 0 * ((-3) - x) ^ 8 +
        (193831471/2048) * (x - (-15/4)) ^ 1 * ((-3) - x) ^ 7 +
        (90237331/256) * (x - (-15/4)) ^ 2 * ((-3) - x) ^ 6 +
        (44595041/64) * (x - (-15/4)) ^ 3 * ((-3) - x) ^ 5 +
        (26102387/32) * (x - (-15/4)) ^ 4 * ((-3) - x) ^ 4 +
        (1167319/2) * (x - (-15/4)) ^ 5 * ((-3) - x) ^ 3 +
        (249460) * (x - (-15/4)) ^ 6 * ((-3) - x) ^ 2 +
        (57872) * (x - (-15/4)) ^ 7 * ((-3) - x) ^ 1 +
        (5488) * (x - (-15/4)) ^ 8 * ((-3) - x) ^ 0) / ((3/4 : ℝ) ^ 8) := by
    unfold quarticLogA
    ring
  rw [eqn]
  apply div_pos _ (by positivity)
  rcases ha.eq_or_lt with ha' | ha'
  · subst x
    norm_num
  · have hl' : 0 < (x - (-15/4)) := by linarith
    positivity

private theorem quartic_log_bernstein_right_inner {x : ℝ} (ha : (-3) ≤ x) (hb : x ≤ (-2)) :
    0 < -quarticLogB x := by
  have hl : 0 ≤ (x - (-3)) := by linarith
  have hr : 0 ≤ ((-2) - x) := by linarith
  have eqn : -quarticLogB x = (
        (776) * (x - (-3)) ^ 0 * ((-2) - x) ^ 6 +
        (5208) * (x - (-3)) ^ 1 * ((-2) - x) ^ 5 +
        (13068) * (x - (-3)) ^ 2 * ((-2) - x) ^ 4 +
        (16352) * (x - (-3)) ^ 3 * ((-2) - x) ^ 3 +
        (10938) * (x - (-3)) ^ 4 * ((-2) - x) ^ 2 +
        (3726) * (x - (-3)) ^ 5 * ((-2) - x) ^ 1 +
        (503) * (x - (-3)) ^ 6 * ((-2) - x) ^ 0) / ((1 : ℝ) ^ 6) := by
    unfold quarticLogB
    ring
  rw [eqn]
  apply div_pos _ (by positivity)
  rcases ha.eq_or_lt with ha' | ha'
  · subst x
    norm_num
  · have hl' : 0 < (x - (-3)) := by linarith
    positivity

private theorem quartic_log_bernstein_right_bound {x : ℝ} (ha : (-2) ≤ x) (hb : x ≤ (1)) :
    0 < quarticLogA x := by
  have hl : 0 ≤ (x - (-2)) := by linarith
  have hr : 0 ≤ ((1) - x) := by linarith
  have eqn : quarticLogA x = (
        (9537) * (x - (-2)) ^ 0 * ((1) - x) ^ 8 +
        (100440) * (x - (-2)) ^ 1 * ((1) - x) ^ 7 +
        (366960) * (x - (-2)) ^ 2 * ((1) - x) ^ 6 +
        (656400) * (x - (-2)) ^ 3 * ((1) - x) ^ 5 +
        (714024) * (x - (-2)) ^ 4 * ((1) - x) ^ 4 +
        (513888) * (x - (-2)) ^ 5 * ((1) - x) ^ 3 +
        (255552) * (x - (-2)) ^ 6 * ((1) - x) ^ 2 +
        (83520) * (x - (-2)) ^ 7 * ((1) - x) ^ 1 +
        (14736) * (x - (-2)) ^ 8 * ((1) - x) ^ 0) / ((3 : ℝ) ^ 8) := by
    unfold quarticLogA
    ring
  rw [eqn]
  apply div_pos _ (by positivity)
  rcases ha.eq_or_lt with ha' | ha'
  · subst x
    norm_num
  · have hl' : 0 < (x - (-2)) := by linarith
    positivity

private theorem quarticLogB_pos_far_left {x : ℝ} (hx : x ≤ -4) : 0 < quarticLogB x := by
  let y := -4 - x
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  rw [show quarticLogB x = 1917 + 5832 * y + 4347 * y ^ 2 + 1440 * y ^ 3 +
      255 * y ^ 4 + 24 * y ^ 5 + y ^ 6 by unfold quarticLogB; dsimp only [y]; ring]
  positivity

def quarticLogNormRoot : ℝ := Real.sqrt 143327232
def quarticLogJ (x : ℝ) : ℝ := quarticLogB x * Real.sqrt (-quarticLogQ x)

private theorem quartic_log_norm_root_pos : 0 < quarticLogNormRoot := Real.sqrt_pos.2 (by norm_num)

private theorem quartic_log_circle {x : ℝ} (hx : quarticLogQ x < 0) :
    quarticLogA x ^ 2 + quarticLogJ x ^ 2 = quarticLogNormRoot ^ 2 := by
  unfold quarticLogJ quarticLogNormRoot
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ -quarticLogQ x), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 143327232)]
  linear_combination quartic_log_norm (K := ℝ) x

theorem quartic_log_left_denom {x : ℝ} (hx : quarticLogQ x < 0) (hl : x ≤ -3) :
    0 < quarticLogNormRoot - quarticLogA x := by
  have h := quartic_log_circle hx
  by_contra! hh
  have hA : quarticLogNormRoot ≤ quarticLogA x := by linarith
  have hsq : quarticLogNormRoot ^ 2 ≤ quarticLogA x ^ 2 := by
    gcongr
    exact quartic_log_norm_root_pos.le
  have hJ : quarticLogJ x = 0 := by nlinarith
  have hB : quarticLogB x = 0 := (mul_eq_zero.mp hJ).resolve_right (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne'
  rcases le_or_gt x (-4) with h₄ | h₄
  · exact (quarticLogB_pos_far_left h₄).ne' hB
  rcases le_or_gt x (-15 / 4) with h₁ | h₁
  · exact (quartic_log_bernstein_left_bound h₄.le h₁).ne' hB
  linarith [quartic_log_bernstein_left_inner h₁.le hl, quartic_log_norm_root_pos]

theorem quartic_log_right_denom {x : ℝ} (hx : quarticLogQ x < 0) (hr : -3 ≤ x) :
    0 < quarticLogNormRoot + quarticLogA x := by
  have h := quartic_log_circle hx
  by_contra! hh
  have hA : quarticLogNormRoot ≤ -quarticLogA x := by linarith
  have hsq : quarticLogNormRoot ^ 2 ≤ (-quarticLogA x) ^ 2 := by
    gcongr
    exact quartic_log_norm_root_pos.le
  rw [neg_sq] at hsq
  have hJ : quarticLogJ x = 0 := by nlinarith
  have hB : quarticLogB x = 0 := (mul_eq_zero.mp hJ).resolve_right (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne'
  rcases le_or_gt x (-2) with h₂ | h₂
  · linarith [quartic_log_bernstein_right_inner hr h₂]
  have h₁ : x < 1 := by
    by_contra! h₁
    have : 0 ≤ x := by linarith
    unfold quarticLogQ at hx
    nlinarith [pow_nonneg this 4, sq_nonneg x]
  linarith [quartic_log_bernstein_right_bound h₂.le h₁.le, quartic_log_norm_root_pos]

def quarticLogLeft (x : ℝ) : ℝ :=
  Real.arctan (quarticLogJ x / (quarticLogNormRoot - quarticLogA x)) / 4

def quarticLogRight (x : ℝ) : ℝ :=
  -Real.arctan (quarticLogJ x / (quarticLogNormRoot + quarticLogA x)) / 4

private theorem deriv_quartic_logJ {x : ℝ} (hx : quarticLogQ x < 0) :
    HasDerivAt quarticLogJ (-8 * x * quarticLogA x / Real.sqrt (-quarticLogQ x)) x := by
  let S := Real.sqrt (-quarticLogQ x)
  have hs : S ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne'
  have hs2 : S ^ 2 = -quarticLogQ x := Real.sq_sqrt (neg_nonneg.mpr hx.le)
  refine ((deriv_quartic_logB x).fun_mul
      ((deriv_quartic_logQ x).neg.sqrt (neg_pos.mpr hx).ne')).congr_deriv ?_
  change quarticLogB' x * S + quarticLogB x * (-quarticLogQ' x / (2 * S)) = -8 * x * quarticLogA x / S
  field_simp [hs]
  rw [hs2]
  linear_combination -quartic_log_differential (K := ℝ) x

private theorem deriv_quartic_log_angle {x ε : ℝ} (hx : quarticLogQ x < 0) (hε : ε ^ 2 = 1)
    (hd : quarticLogNormRoot + ε * quarticLogA x ≠ 0) :
    HasDerivAt (fun t => -ε * Real.arctan (quarticLogJ t / (quarticLogNormRoot + ε * quarticLogA t)) / 4)
      (x / Real.sqrt (-quarticLogQ x)) x := by
  let S := Real.sqrt (-quarticLogQ x)
  let D := quarticLogNormRoot
  let A := quarticLogA x
  let J := quarticLogJ x
  let P := D + ε * A
  have hs : S ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hx)).ne'
  have hD : D ≠ 0 := quartic_log_norm_root_pos.ne'
  have hP : P ≠ 0 := hd
  have hcircle : A ^ 2 + J ^ 2 = D ^ 2 := quartic_log_circle hx
  have hden : 1 + (J / P) ^ 2 = 2 * D / P := by
    apply (eq_div_iff hP).2
    field_simp [hP]
    dsimp only [P]
    linear_combination hcircle + A ^ 2 * hε
  have hA : HasDerivAt quarticLogA (8 * x * J / S) x := by
    convert deriv_quartic_logA x using 1
    change 8 * x * (quarticLogB x * S) / S = _
    field_simp [hs]
  have dP := (hA.const_mul ε).const_add D
  have dR := (deriv_quartic_logJ hx).fun_div dP hP
  have d := (((Real.hasDerivAt_arctan' _).comp x dR).const_mul (-ε)).div_const 4
  refine d.congr_deriv ?_
  change -ε * ((1 + (J / P) ^ 2)⁻¹ *
    ((-8 * x * A / S * P - J * (ε * (8 * x * J / S))) / P ^ 2)) / 4 = x / S
  rw [hden]
  field_simp [hP, hs, hD]
  dsimp only [P]
  linear_combination 8 * x * (ε ^ 2 * hcircle + D ^ 2 * hε)

private theorem deriv_quartic_log_left {x : ℝ} (hx : quarticLogQ x < 0) (hl : x ≤ -3) :
    HasDerivAt quarticLogLeft (x / Real.sqrt (-quarticLogQ x)) x := by
  have hd := (quartic_log_left_denom hx hl).ne'
  unfold quarticLogLeft
  simpa only [ neg_neg, one_mul, neg_one_mul, ← sub_eq_add_neg] using
    deriv_quartic_log_angle hx (ε := -1) (by norm_num) (by simpa [sub_eq_add_neg] using hd)

private theorem deriv_quartic_log_right {x : ℝ} (hx : quarticLogQ x < 0) (hr : -3 ≤ x) :
    HasDerivAt quarticLogRight (x / Real.sqrt (-quarticLogQ x)) x := by
  have hd := (quartic_log_right_denom hx hr).ne'
  unfold quarticLogRight
  simpa only [ one_mul, neg_one_mul] using
    deriv_quartic_log_angle hx (ε := 1) (by norm_num) (by simpa using hd)

private theorem quartic_log_angle_agree {x : ℝ} (hx : quarticLogQ x < 0)
    (hB : quarticLogB x < 0) : quarticLogLeft x - quarticLogRight x = -Real.pi / 8 := by
  let D := quarticLogNormRoot
  let A := quarticLogA x
  let J := quarticLogJ x
  have hJ : J < 0 := mul_neg_of_neg_of_pos hB (Real.sqrt_pos.2 (neg_pos.mpr hx))
  have hcircle : A ^ 2 + J ^ 2 = D ^ 2 := quartic_log_circle hx
  have hle : |A| ≤ D := by
    have hh : A ^ 2 ≤ D ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq hh quartic_log_norm_root_pos.le
  have hprod : (D - A) * (D + A) = J ^ 2 := by linear_combination -hcircle
  have hd₀ := mul_ne_zero_iff.mp (hprod ▸ pow_ne_zero 2 hJ.ne)
  have hp : 0 < D + A := lt_of_le_of_ne (by linarith [(abs_le.mp hle).1]) (Ne.symm hd₀.2)
  have hinv : J / (D - A) = (J / (D + A))⁻¹ := by
    rw [inv_div]
    apply (div_eq_div_iff hd₀.1 hJ.ne).2
    linear_combination -hprod
  have harc := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hJ hp)
  change Real.arctan (J / (D - A)) / 4 - -Real.arctan (J / (D + A)) / 4 = _
  rw [hinv, harc]
  ring

/-- Full real primitive on `Q < 0`. The clamp to the join point `-3`
keeps each arctangent in its own chart, without dropping any points. -/
def quarticLogNegativePrimitive (x : ℝ) : ℝ :=
  quarticLogLeft (min x (-3)) + quarticLogRight (max x (-3))

/-- No derivative of a clamp is taken at the seam: the two arctangent
charts differ by a constant on a neighborhood of the seam. -/
theorem hasDerivAt_quartic_log_negative_real {x : ℝ} (hx : quarticLogQ x < 0) :
    HasDerivAt quarticLogNegativePrimitive (x / Real.sqrt (-quarticLogQ x)) x := by
  rcases lt_trichotomy x (-3) with hl | he | hr
  · apply ((deriv_quartic_log_left hx hl.le).add_const (quarticLogRight (-3))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with t ht
    exact congrArg₂ (· + ·) (congrArg quarticLogLeft (min_eq_left ht.le))
      (congrArg quarticLogRight (max_eq_right ht.le))
  · subst x
    have hQ : Continuous (quarticLogQ (K := ℝ)) := by unfold quarticLogQ; fun_prop
    have hB : Continuous (quarticLogB (K := ℝ)) := by unfold quarticLogB; fun_prop
    have hBs : quarticLogB (-3 : ℝ) < 0 := by norm_num [quarticLogB]
    have nearQ := hQ.continuousAt (Iio_mem_nhds hx)
    have nearB := hB.continuousAt (Iio_mem_nhds hBs)
    refine ((deriv_quartic_log_right hx le_rfl).add_const (quarticLogLeft (-3))).congr_of_eventuallyEq ?_
    filter_upwards [nearQ, nearB] with t ht hb
    rcases le_total t (-3) with ht' | ht'
    · unfold quarticLogNegativePrimitive
      rw [min_eq_left ht', max_eq_right ht']
      linarith [quartic_log_angle_agree ht hb, quartic_log_angle_agree hx hBs]
    · unfold quarticLogNegativePrimitive
      rw [min_eq_right ht', max_eq_left ht', add_comm]
  · apply ((deriv_quartic_log_right hx hr.le).const_add (quarticLogLeft (-3))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact congrArg₂ (· + ·) (congrArg quarticLogLeft (min_eq_right ht.le))
      (congrArg quarticLogRight (max_eq_left ht.le))

end OSR.Toolkit
