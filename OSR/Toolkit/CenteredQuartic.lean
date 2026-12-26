module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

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

end OSR.Toolkit
