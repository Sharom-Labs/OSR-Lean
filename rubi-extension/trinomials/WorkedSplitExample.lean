import OSR.RubiExtension.Chapter01.Section01_02_02_04.FactorExample
import OSR.RubiExtension.Toolkit.LegendreReal
import Mathlib.Tactic

open OSR.Heads OSR.RubiExtension.Trinomials OSR.RubiExtension.Toolkit Real

/-- End-to-end positive-intercept instance of work problem 38978. -/
theorem worked_split_example (x : ℝ) :
    let U (v : ℝ) := 4 + 2 * v ^ 2
    let V (v : ℝ) := 2 + 2 * v ^ 2
    let W (v : ℝ) := 1 + 3 * v ^ 2
    let φ (v : ℝ) := arcsin (sqrt (5 / 2) * v / sqrt (W v))
    let S := sqrt (5 / 2) * (sqrt 4 * sqrt 2)
    HasDerivAt (fun v => 3 / 4 * (v * sqrt (U v) * sqrt (V v) / sqrt (W v)) +
      ((5 / 3) * realEllipticF (φ v) (4 / 5) - (8 / 3) * realEllipticPi (6 / 5) (φ v) (4 / 5) -
        5 * realEllipticE (φ v) (4 / 5)) / S)
      (x ^ 2 * sqrt (W x) / sqrt (2 + 3 * x ^ 2 + x ^ 4)) x := by
  intro U V W φ S
  let Y := sqrt (U x) * sqrt (V x) * sqrt (W x)
  let F := fun v => realEllipticF (φ v) (4 / 5) / S
  let E := fun v => 2 * realEllipticE (φ v) (4 / 5) / S
  let P := fun v => (realEllipticPi (6 / 5) (φ v) (4 / 5) - realEllipticF (φ v) (4 / 5)) / (3 * S)
  have ha : 0 < 1 + (1 / 2 : ℝ) * x ^ 2 := by positivity
  have hb : 0 < 1 + (1 : ℝ) * x ^ 2 := by positivity
  have hc : 0 < W x := by unfold W; positivity
  have hγ : (1 / 2 : ℝ) < 3 := by norm_num
  have hy : Y = (sqrt (1 + (1 / 2 : ℝ) * x ^ 2) * sqrt (1 + (1 : ℝ) * x ^ 2) * sqrt (W x)) * (sqrt 4 * sqrt 2) := by
    unfold Y
    rw [show U x = 4 * (1 + (1 / 2 : ℝ) * x ^ 2) by unfold U; ring,
      show V x = 2 * (1 + (1 : ℝ) * x ^ 2) by unfold V; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hFn := real_three_radical_first hγ ha hb hc
  have hEn := real_three_radical_elliptic_e hγ ha hb hc
  have hcEq : 1 - (6 / 5 : ℝ) * (sqrt (3 - 1 / 2) * x / sqrt (W x)) ^ 2 = 1 / W x := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 - 1 / 2), Real.sq_sqrt hc.le]
    field_simp [hc.ne']
    unfold W
    ring
  have hPn := real_three_radical_third hγ ha hb hc (n := 6 / 5) (hcEq ▸ (one_div_ne_zero hc.ne'))
  have hF : HasDerivAt F (1 / Y) x := by
    have h := hFn.div_const (sqrt 4 * sqrt 2)
    simp only [div_div, ← hy, ← one_div] at h
    convert h using 1
    · funext v
      simp [F, S, φ, W]
      norm_num
    · exact congrArg (fun z : ℝ => 1 / z) hy
  have hE : HasDerivAt E ((V x / W x) / Y) x := by
    have h := (hEn.div_const (sqrt 4 * sqrt 2)).const_mul 2
    convert h using 1
    · funext v
      simp [E, S, φ, W, div_div]
      norm_num
      ring
    · let D := sqrt (1 + (1 / 2 : ℝ) * x ^ 2) * sqrt (1 + (1 : ℝ) * x ^ 2) * sqrt (W x)
      change V x / W x / Y = 2 * (((1 + 1 * x ^ 2) / W x / D) / (sqrt 4 * sqrt 2))
      rw [div_div _ D, ← show Y = D * (sqrt 4 * sqrt 2) from hy, ← mul_div_assoc, ← mul_div_assoc]
      congr 1
      unfold V
      ring
  have hP : HasDerivAt P (x ^ 2 / Y) x := by
    have h := ((hPn.fun_sub hFn).div_const (sqrt 4 * sqrt 2)).div_const 3
    convert h using 1
    · funext v
      simp [P, S, φ, W, div_div, sub_div]
      norm_num
      ring
    · let D := sqrt (1 + (1 / 2 : ℝ) * x ^ 2) * sqrt (1 + (1 : ℝ) * x ^ 2) * sqrt (W x)
      have hd : D ≠ 0 := by dsimp [D]; positivity
      have hscale : sqrt (4 : ℝ) * sqrt 2 ≠ 0 := by positivity
      change x ^ 2 / Y =
        (((1 - (6 / 5 : ℝ) * (sqrt (3 - 1 / 2) * x / sqrt (W x)) ^ 2) * D)⁻¹ - D⁻¹) /
          (sqrt 4 * sqrt 2) / 3
      rw [hcEq, hy]
      change x ^ 2 / (D * (sqrt 4 * sqrt 2)) = _
      field_simp [hc.ne', hd, hscale]
      unfold W
      ring
  refine (factor_example_moments hF hE hP).congr_of_eventuallyEq (.of_forall fun v => ?_)
  unfold F E P
  ring

/-- Work problem 38414, with a negative leading coefficient. -/
theorem worked_negative_split_example {x : ℝ} (hx : x ^ 2 < 1) :
    HasDerivAt (fun v => realEllipticPi (2 / 3)
      (arcsin (sqrt 3 * v / sqrt (1 + 2 * v ^ 2))) (1 / 3) / sqrt 3)
      (sqrt (1 + 2 * x ^ 2) / sqrt (1 - x ^ 4)) x := by
  let A := 1 - x ^ 2
  let B := 1 + x ^ 2
  let W := 1 + 2 * x ^ 2
  have ha : 0 < A := sub_pos.2 hx
  have hb : 0 < B := by unfold B; positivity
  have hw : 0 < W := by unfold W; positivity
  have hA : 0 < 1 + (-1 : ℝ) * x ^ 2 := by simpa [A, sub_eq_add_neg] using ha
  have hB : 0 < 1 + (1 : ℝ) * x ^ 2 := by simpa [B] using hb
  have hγ : (-1 : ℝ) < 2 := by norm_num
  have hEq : 1 - (2 / 3 : ℝ) * (sqrt (2 - -1) * x / sqrt W) ^ 2 = 1 / W := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 - -1), Real.sq_sqrt hw.le]
    field_simp [hw.ne']
    unfold W
    ring
  have h := real_three_radical_third hγ hA hB hw (n := 2 / 3) (hEq ▸ (one_div_ne_zero hw.ne'))
  convert h using 1
  · funext v
    norm_num
  · change sqrt W / sqrt (1 - x ^ 4) =
      ((1 - (2 / 3 : ℝ) * (sqrt (2 - -1) * x / sqrt W) ^ 2) *
        (sqrt (1 + (-1 : ℝ) * x ^ 2) * sqrt (1 + (1 : ℝ) * x ^ 2) * sqrt W))⁻¹
    rw [hEq, show 1 + (-1 : ℝ) * x ^ 2 = A by unfold A; ring, show 1 + (1 : ℝ) * x ^ 2 = B by unfold B; ring]
    rw [show 1 - x ^ 4 = A * B by unfold A B; ring, Real.sqrt_mul ha.le]
    have hw₂ : sqrt W ^ 2 = W := Real.sq_sqrt hw.le
    field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 hw).ne', hw.ne']
    linear_combination hw₂
