module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.AppellF1
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section

namespace OSR.RubiExtension.Trinomials.SharedFactor

open Real (arcsin sqrt)
open OSR.Heads (realEllipticE hasDerivAt_realEllipticE)

noncomputable section

/-- After the shared-factor collapse, the two-binomial primitive on the
bounded chart of the unit-coefficient instance of the work problem. -/
theorem unit_example {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun v => (realEllipticE (arcsin v) (-1) +
      v * sqrt (1 - v ^ 2) / sqrt (1 + v ^ 2)) / 2)
      ((1 - x ^ 2) / sqrt (1 - x ^ 4) ^ 3) x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  have hA : 0 < 1 - x ^ 2 := sub_pos.2 (by nlinarith [mul_pos (sub_pos.2 hx₂) (by linarith : 0 < 1 + x)])
  have hB : 0 < 1 + x ^ 2 := by positivity
  let A := sqrt (1 - x ^ 2)
  let B := sqrt (1 + x ^ 2)
  have ha : 0 < A := Real.sqrt_pos.2 hA
  have hb : 0 < B := Real.sqrt_pos.2 hB
  have hA₂ : A ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hA.le
  have hB₂ : B ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hB.le
  have hφ := Real.hasDerivAt_arcsin hx₁.ne' hx₂.ne
  have hSin := Real.sin_arcsin hx₁.le hx₂.le
  have hE : HasDerivAt (fun v => realEllipticE (arcsin v) (-1)) (B / A) x := by
    apply ((hasDerivAt_realEllipticE (arcsin x) (-1)).comp x hφ).congr_deriv
    simp only [hSin, A, B, neg_one_mul, sub_neg_eq_add, div_eq_mul_inv, one_mul]
  have hA' := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hA.ne'
  have hB' := ((hasDerivAt_pow 2 x).const_add 1).sqrt hB.ne'
  have hRat := ((hasDerivAt_id x).fun_mul hA').fun_div hB' hb.ne'
  have hAB : A * B = sqrt (1 - x ^ 4) := by
    unfold A B
    rw [← Real.sqrt_mul hA.le]
    congr 1
    ring
  refine ((hE.fun_add hRat).div_const 2).congr_deriv ?_
  rw [← hAB]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]

  change (B / A + ((1 * A + x * (-(2 * x) / (2 * A))) * B - x * A * (2 * x / (2 * B))) / B ^ 2) / 2 =
    (1 - x ^ 2) / (A * B) ^ 3
  rw [show (1 - x ^ 2) / (A * B) ^ 3 = 1 / (A * B ^ 3) by
    rw [← hA₂]
    field_simp [ha.ne', hb.ne']]
  field_simp [ha.ne', hb.ne']
  ring_nf
  nlinarith [hA₂, hB₂]

/-- The positive-coefficient bounded chart of the shared-factor work problem. -/
theorem bounded_example {d e x : ℝ} (hd : 0 < d) (he : 0 < e) (hx : e * x ^ 2 < d) :
    let κ := sqrt (e / d)
    HasDerivAt (fun v =>
      let u := κ * v
      ((realEllipticE (arcsin u) (-1) + u * sqrt (1 - u ^ 2) / sqrt (1 + u ^ 2)) / 2) /
        (d ^ 2 * κ)) ((d - e * x ^ 2) / sqrt (d ^ 2 - e ^ 2 * x ^ 4) ^ 3) x := by
  intro κ
  let u := κ * x
  have hκ : 0 < κ := Real.sqrt_pos.2 (div_pos he hd)
  have hκ₂ : κ ^ 2 = e / d := Real.sq_sqrt (div_nonneg he.le hd.le)
  have hU : d * u ^ 2 = e * x ^ 2 := by
    rw [show u ^ 2 = κ ^ 2 * x ^ 2 from mul_pow κ x 2, hκ₂]
    field_simp [hd.ne']
  have hA : u ^ 2 < 1 := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left h hd.le
    rw [hU, mul_one] at h'
    exact (not_lt_of_ge h') hx
  have hu : |u| < 1 := by
    have h := sq_abs u
    nlinarith [abs_nonneg u]
  have hs : d ^ 2 - e ^ 2 * x ^ 4 = d ^ 2 * (1 - u ^ 4) := by
    linear_combination (d * u ^ 2 + e * x ^ 2) * hU
  have hS : sqrt (d ^ 2 - e ^ 2 * x ^ 4) = d * sqrt (1 - u ^ 4) := by
    rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  have h := ((unit_example hu).comp x ((hasDerivAt_id x).const_mul κ)).div_const (d ^ 2 * κ)
  refine h.congr_deriv ?_
  have hD : 0 < 1 - u ^ 4 := by
    have h' := mul_pos (sub_pos.2 hA) (show 0 < 1 + u ^ 2 by positivity)
    convert h' using 1
    ring
  rw [hS, mul_pow, show d - e * x ^ 2 = d * (1 - u ^ 2) by linarith]
  field_simp [hd.ne', hκ.ne', (Real.sqrt_pos.2 hD).ne']
  unfold u; rw [mul_pow]


/-- The released two-binomial Appell fallback, instantiated on the exact
residual of the shared-factor rule, differentiates to the source of 37450. -/
theorem bounded_released_appell_example {d h x : ℝ} (hd : 0 < d) (hh : 0 < h) (hx : h * x ^ 2 < d) :
    let κ := h / d
    HasDerivAt (fun v => v / d ^ 2 * OSR.Toolkit.realAppellF1 (1 / 2) (1 / 2) (3 / 2)
      (κ * v ^ 2) (-κ * v ^ 2)) ((d - h * x ^ 2) / sqrt (d ^ 2 - h ^ 2 * x ^ 4) ^ 3) x := by
  intro κ
  let U := 1 - κ * x ^ 2
  let V := 1 + κ * x ^ 2
  have hκ : 0 < κ := div_pos hh hd
  have hU : 0 < U := sub_pos.2 (by
    dsimp only [κ]
    rw [div_mul_eq_mul_div, div_lt_one hd]
    exact hx)
  have hV : 0 < V := by dsimp [V]; positivity
  have ht : ¬OSR.Toolkit.IsNonpositiveInteger (1 / 2 : ℝ) :=
    OSR.Toolkit.Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by norm_num)
  obtain ⟨F', hF, hEq⟩ := OSR.Toolkit.realAppellF1_deriv (b₁ := 1 / 2) (b₂ := 3 / 2)
    (k₁ := κ) (k₂ := -κ) (s := x ^ 2) ht (.inl (sub_pos.1 hU)) (.inl (by
      change 0 < 1 + κ * x ^ 2 at hV; rw [neg_mul]; linarith))
  have hU' : U ^ (-(1 / 2) : ℝ) = (sqrt U)⁻¹ := by rw [Real.rpow_neg hU.le, Real.sqrt_eq_rpow]
  have hV' : V ^ (-(3 / 2) : ℝ) = (sqrt V ^ 3)⁻¹ := by
    rw [Real.rpow_neg hV.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]
    norm_num
  have hProd : d ^ 2 - h ^ 2 * x ^ 4 = d ^ 2 * (U * V) := by
    dsimp [U, V, κ]
    field_simp [hd.ne']
    ring
  have hRad : sqrt (d ^ 2 - h ^ 2 * x ^ 4) = d * (sqrt U * sqrt V) := by
    rw [hProd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le, Real.sqrt_mul hU.le]
  have hNum : d - h * x ^ 2 = d * sqrt U ^ 2 := by
    rw [Real.sq_sqrt hU.le]
    dsimp [U, κ]
    field_simp [hd.ne']
  have hdX := ((hasDerivAt_id x).div_const (d ^ 2)).fun_mul (hF.comp (h := fun v : ℝ => v ^ 2) x (hasDerivAt_pow 2 x))
  refine hdX.congr_deriv ?_
  have hSource : (d - h * x ^ 2) / sqrt (d ^ 2 - h ^ 2 * x ^ 4) ^ 3 =
      (U ^ (-(1 / 2) : ℝ) * V ^ (-(3 / 2) : ℝ)) / d ^ 2 := by
    rw [hRad, hNum, hU', hV']
    field_simp [hd.ne', (Real.sqrt_pos.2 hU).ne', (Real.sqrt_pos.2 hV).ne']
  rw [hSource]
  rw [neg_mul, sub_neg_eq_add] at hEq

  change x ^ 2 * F' + (1 / 2) * _ = (1 / 2) * (U ^ (-(1 / 2) : ℝ) * V ^ (-(3 / 2) : ℝ)) at hEq

  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hd.ne']
  simp only [Function.comp_apply]

  linear_combination 2 * hEq

end

end OSR.RubiExtension.Trinomials.SharedFactor
