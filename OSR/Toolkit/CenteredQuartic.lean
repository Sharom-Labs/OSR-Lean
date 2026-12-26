module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rational primitives of a centered reciprocal quartic

The numerator is `C (y² + k)` and the denominator is reciprocal up to the
involution `y ↦ -k/y`. The polynomial identity below uses the projective pair
`(y²-k, y)` to stay valid at `y=0`. -/

namespace OSR.Toolkit

variable {K : Type*} [Field K] [CharZero K]

def centeredQuartic (e j l k y : K) : K :=
  e * y ^ 4 + j * y ^ 3 + l * y ^ 2 - j * k * y + e * k ^ 2

def centeredQuarticU (e j k y : K) : K := 2 * e * (y ^ 2 - k) + j * y

def centeredQuarticDiscr (e j l k : K) : K := j ^ 2 - 4 * e * (l + 2 * e * k)

/-- The two coefficient equations say that the centered quartic has linear
coefficient `-j*k` and constant coefficient `e*k²`. -/
theorem centered_quartic_coefficients {A B C a b c d e : K} (hC : C ≠ 0)
    (h₁ : B ^ 2 * d + 2 * C * (b * C + A * d) - 2 * B * (c * C + 2 * A * e) = 0)
    (h₂ : 2 * B ^ 2 * c * C - 8 * a * C ^ 3 - B ^ 3 * d - 4 * A * B * C * d +
      4 * A * (B ^ 2 + 2 * A * C) * e = 0) :
    let u := B / (2 * C)
    let k := A / C - u ^ 2
    let j := d - 4 * e * u
    let l := c - 3 * d * u + 6 * e * u ^ 2
    (∀ x, A + B * x + C * x ^ 2 = C * ((x + u) ^ 2 + k)) ∧
    (∀ x, a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = centeredQuartic e j l k (x + u)) ∧
    C * (2 * e * (B * d - 4 * A * e) + C * (d ^ 2 - 4 * c * e)) =
      C ^ 2 * centeredQuarticDiscr e j l k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x; field_simp; ring
  · intro x; unfold centeredQuartic
    field_simp
    linear_combination 8 * C ^ 2 * x * h₁ - 2 * C * h₂
  · unfold centeredQuarticDiscr
    field_simp; ring

omit [CharZero K] in
theorem centered_quartic_factor {e j l k q y : K}
    (hq : q ^ 2 = centeredQuarticDiscr e j l k) :
    (centeredQuarticU e j k y + q * y) * (centeredQuarticU e j k y - q * y) =
      4 * e * centeredQuartic e j l k y := by
  unfold centeredQuarticDiscr at hq
  unfold centeredQuarticU centeredQuartic
  linear_combination -y ^ 2 * hq

section Derivative

variable {F : Type*} [NontriviallyNormedField F]

private theorem hasDerivAt_centeredQuarticU (e j k y : F) :
    HasDerivAt (centeredQuarticU e j k) (4 * e * y + j) y := by
  have dx := hasDerivAt_id' y
  refine ((((dx.pow 2).sub_const k).const_mul (2 * e)).add (dx.const_mul j)).congr_deriv ?_
  ring

end Derivative

/-- The logarithms of the two real factors are defined on the entire source domain. -/
theorem hasDerivAt_centered_quartic_log_real {e j l k q y : ℝ}
    (he : e ≠ 0) (hq0 : q ≠ 0) (hq : q ^ 2 = centeredQuarticDiscr e j l k)
    (hP : centeredQuartic e j l k y ≠ 0) :
    HasDerivAt (fun x => (Real.log (centeredQuarticU e j k x - q * x) -
      Real.log (centeredQuarticU e j k x + q * x)) / q)
      ((y ^ 2 + k) / centeredQuartic e j l k y) y := by
  have hf := centered_quartic_factor (y := y) hq
  have hn := hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) he) hP
  have du := hasDerivAt_centeredQuarticU e j k y
  have dv := (hasDerivAt_id' y).const_mul q
  refine ((((du.sub dv).log (right_ne_zero_of_mul hn)).sub
    ((du.add dv).log (left_ne_zero_of_mul hn))).div_const q).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, mul_one]
  rw [show centeredQuartic e j l k y =
    (centeredQuarticU e j k y + q * y) * (centeredQuarticU e j k y - q * y) / (4 * e) by
    rw [hf, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) he)]]
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  set U := centeredQuarticU e j k y
  change (((4 * e * y + j - q) / (U - q * y) - (4 * e * y + j + q) / (U + q * y)) / q) = _
  rw [div_div_eq_mul_div]
  apply (div_eq_div_iff hq0 hn).2
  rw [div_sub_div _ _ hv hu, mul_comm (U - q * y) (U + q * y), div_mul_cancel₀ _ hn]
  dsimp only [U]
  unfold centeredQuarticU
  ring

def centeredQuarticRatio (e j k q y : ℂ) : ℂ :=
  (centeredQuarticU e j k y - q * y) / (centeredQuarticU e j k y + q * y)

theorem hasDerivAt_centered_quartic_ratio {e j l k q y : ℂ}
    (he : e ≠ 0) (hq : q ^ 2 = centeredQuarticDiscr e j l k) (hP : centeredQuartic e j l k y ≠ 0) :
    HasDerivAt (centeredQuarticRatio e j k q)
      (q * ((y ^ 2 + k) / centeredQuartic e j l k y) * centeredQuarticRatio e j k q y) y := by
  have hf := centered_quartic_factor (y := y) hq
  have hn := hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) he) hP
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  have du := hasDerivAt_centeredQuarticU e j k y
  have dv := (hasDerivAt_id' y).const_mul q
  refine ((du.sub dv).div (du.add dv) hu).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, mul_one, centeredQuarticRatio]
  rw [show centeredQuartic e j l k y =
    (centeredQuarticU e j k y + q * y) * (centeredQuarticU e j k y - q * y) / (4 * e) by
    rw [hf, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) he)]]
  set U := centeredQuarticU e j k y
  set A := U + q * y
  set B := U - q * y
  have hA : A = U + q * y := rfl
  have hB : B = U - q * y := rfl
  clear_value A B
  field_simp [hu, hv, he]
  rw [hA, hB]
  dsimp [U, centeredQuarticU]
  ring

/-- A sign choice allows either principal-log chart. -/
theorem hasDerivAt_centered_quartic_log_complex {e j l k q σ y : ℂ}
    (he : e ≠ 0) (hq0 : q ≠ 0) (hq : q ^ 2 = centeredQuarticDiscr e j l k)
    (hP : centeredQuartic e j l k y ≠ 0)
    (hcut : σ * ((centeredQuarticU e j k y - q * y) /
      (centeredQuarticU e j k y + q * y)) ∈ Complex.slitPlane) :
    HasDerivAt (fun x => Complex.log (σ * ((centeredQuarticU e j k x - q * x) /
      (centeredQuarticU e j k x + q * x))) / q)
      ((y ^ 2 + k) / centeredQuartic e j l k y) y := by
  have hf := centered_quartic_factor (y := y) hq
  have hn := hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) he) hP
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  have hs := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hcut)
  have du := hasDerivAt_centeredQuarticU e j k y
  have dv := (hasDerivAt_id' y).const_mul q
  refine (((((du.sub dv).div (du.add dv) hu).const_mul σ).clog hcut).div_const q).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, mul_one]
  rw [show centeredQuartic e j l k y =
    (centeredQuarticU e j k y + q * y) * (centeredQuarticU e j k y - q * y) / (4 * e) by
    rw [hf, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) he)]]
  field_simp [hu, hv]
  unfold centeredQuarticU
  ring

def centeredQuarticL (e j l k y : ℝ) : ℝ :=
  e * y ^ 2 + j * y + l + 2 * e * k

/-- The second argument in the arctangent difference, with the common
scale `q` still to be divided out. -/
def centeredQuarticAtanArg (e j l k y : ℝ) : ℝ :=
  j + 2 * e * y - 2 * y * centeredQuarticL e j l k y / k

/-- No variable denominators are introduced. -/
theorem hasDerivAt_centered_quartic_atan {e j l k q y : ℝ}
    (he : e ≠ 0) (hk : k ≠ 0) (hq0 : q ≠ 0) (hq : q ^ 2 = -centeredQuarticDiscr e j l k)
    (hP : centeredQuartic e j l k y ≠ 0) :
    HasDerivAt (fun x => 2 * (Real.arctan ((j + 2 * e * x) / q) -
      Real.arctan (centeredQuarticAtanArg e j l k x / q)) / q)
      ((y ^ 2 + k) / centeredQuartic e j l k y) y := by
  let L := centeredQuarticL e j l k y
  let T := j + 2 * e * y
  let S := centeredQuarticAtanArg e j l k y
  let P := centeredQuartic e j l k y
  have hT : q ^ 2 + T ^ 2 = 4 * e * L := by
    dsimp [T, L, centeredQuarticL]
    unfold centeredQuarticDiscr at hq
    linear_combination hq
  have hS : q ^ 2 + S ^ 2 = 4 * L * P / k ^ 2 := by
    dsimp [S, centeredQuarticAtanArg, P, T, L, centeredQuarticL, centeredQuartic]
    field_simp
    unfold centeredQuarticDiscr at hq
    linear_combination k ^ 2 * hq
  have hL : L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hT
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq0) (sq_nonneg _)).ne' hT
  have dx := hasDerivAt_id' y
  have dT : HasDerivAt (fun x => j + 2 * e * x) (2 * e) y := by
    simpa only [mul_one] using (dx.const_mul (2 * e)).const_add j
  have dL : HasDerivAt (centeredQuarticL e j l k) T y := by
    refine (((((dx.pow 2).const_mul e).add (dx.const_mul j)).add_const l).add_const (2 * e * k)).congr_deriv ?_
    dsimp only [T]; ring
  have dS := dT.sub ((((dx.const_mul 2).mul dL)).div_const k)
  have d := ((((dT.div_const q).arctan).sub ((dS.div_const q).arctan)).const_mul 2).div_const q
  refine d.congr_deriv ?_
  simp only [one_div, inv_mul_eq_div]
  change 2 * ((2 * e / q) / (1 + (T / q) ^ 2) -
    ((2 * e - (2 * 1 * L + 2 * y * T) / k) / q) / (1 + (S / q) ^ 2)) / q = _
  rw [show 1 + (T / q) ^ 2 = (q ^ 2 + T ^ 2) / q ^ 2 by field_simp,
    show 1 + (S / q) ^ 2 = (q ^ 2 + S ^ 2) / q ^ 2 by field_simp, hT, hS]
  change _ = (y ^ 2 + k) / P
  have hP' : P ≠ 0 := hP
  field_simp [hP', hL, he, hk, hq0]
  dsimp [L, T, P, centeredQuarticL, centeredQuartic]
  ring

/-- When `k=0`, cancel the common square before taking the primitive. -/
theorem hasDerivAt_centered_quartic_atan_zero {e j l q y : ℝ}
    (hq0 : q ≠ 0) (hq : q ^ 2 = -centeredQuarticDiscr e j l 0)
    (hP : centeredQuartic e j l 0 y ≠ 0) :
    HasDerivAt (fun x => 2 * Real.arctan ((j + 2 * e * x) / q) / q)
      (y ^ 2 / centeredQuartic e j l 0 y) y := by
  let T := j + 2 * e * y
  let L := e * y ^ 2 + j * y + l
  have hT : q ^ 2 + T ^ 2 = 4 * e * L := by
    dsimp [T, L]; unfold centeredQuarticDiscr at hq
    linear_combination hq
  have hL : L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hT
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq0) (sq_nonneg _)).ne' hT
  have he : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hT
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq0) (sq_nonneg _)).ne' hT
  have hfac : centeredQuartic e j l 0 y = y ^ 2 * L := by unfold centeredQuartic L; ring
  have hy : y ≠ 0 := fun h => hP (by rw [hfac, h]; simp)
  have dT : HasDerivAt (fun x => j + 2 * e * x) (2 * e) y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (2 * e)).const_add j)
  refine ((((dT.div_const q).arctan).const_mul 2).div_const q).congr_deriv ?_
  simp only [one_div, inv_mul_eq_div]
  change 2 * ((2 * e / q) / (1 + (T / q) ^ 2)) / q = _
  rw [show 1 + (T / q) ^ 2 = (q ^ 2 + T ^ 2) / q ^ 2 by field_simp, hT, hfac]
  field_simp [hq0, he, hL, hy]
  norm_num

end OSR.Toolkit
