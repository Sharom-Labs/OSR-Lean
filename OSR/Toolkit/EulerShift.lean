module

public import OSR.Toolkit.EulerSubstitutions

@[expose] public section

/-!
# Euler's substitution `y = d + e x + f √(a + b x + c x²)`

`euler_shift` and `euler_even` give the derivative of `y` and the numerator of the new integrand for `e² = c f²`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Euler's substitution `y = d + e x + f R` for `R² = a + b x + c x²` and `e² = c f²`: with
`W = -2 d e + b f² + 2 e y`, the derivative of `y` is `W/(2 f R)`, and the numerator of the new integrand is `f R W`. -/
theorem euler_shift {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d e f x R : 𝕜} (hd : b ^ 2 + -1 * 4 * a * c ≠ 0)
    (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0) (hR : R ^ 2 = a + b * x + c * x ^ 2) (h0 : R ≠ 0) :
    -2 * d * e + b * f ^ 2 + 2 * e * (d + e * x + f * R) ≠ 0 ∧
      d ^ 2 * e + -1 * (b * d + -1 * a * e) * f ^ 2 + -1 * (2 * d * e + -1 * b * f ^ 2) * (d + e * x + f * R) +
        e * (d + e * x + f * R) ^ 2 = f * R * (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * x + f * R)) ∧
      e + f * ((b + 2 * c * x) * (2 * R)⁻¹) =
        (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * x + f * R)) * (2 * f * R)⁻¹ := by
  have k : d ^ 2 * e + -1 * (b * d + -1 * a * e) * f ^ 2 + -1 * (2 * d * e + -1 * b * f ^ 2) * (d + e * x + f * R) +
        e * (d + e * x + f * R) ^ 2 = f * R * (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * x + f * R)) := by
    linear_combination (-e * f ^ 2) * hR + (e * x ^ 2) * he
  refine ⟨fun h => ?_, k, ?_⟩
  · rw [h, mul_zero] at k
    refine mul_ne_zero (pow_ne_zero 4 f0) hd ?_
    linear_combination (-4 * e) * k + (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * x + f * R)) * h + 4 * a * f ^ 2 * he
  · field_simp
    linear_combination (-2 * x) * he
/-- `euler_shift` for the root of a quadratic polynomial, near a point where the root has a value. -/
theorem Laws.euler_shift {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I)
    {a b c d e f t : 𝕜} (hd : b ^ 2 + -1 * 4 * a * c ≠ 0) (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2) :
    ∀ᶠ v in 𝓝 t, I.root (a + b * v + c * v ^ 2) 2 ^ 2 = a + b * v + c * v ^ 2 ∧ I.root (a + b * v + c * v ^ 2) 2 ≠ 0 ∧
      -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) ≠ 0 ∧
      d ^ 2 * e + -1 * (b * d + -1 * a * e) * f ^ 2 +
        -1 * (2 * d * e + -1 * b * f ^ 2) * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) +
        e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) ^ 2 = f * I.root (a + b * v + c * v ^ 2) 2 *
          (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) ∧
      HasStrictDerivAt (fun w => d + e * w + f * I.root (a + b * w + c * w ^ 2) 2)
        ((-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) *
          (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹) v := by
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨h1, h2, h3⟩ := quadratic_root L E (fun h => hd (by linear_combination h)) hv
  obtain ⟨k1, k2, k3⟩ := Toolkit.euler_shift (d := d) hd he f0 h1 h2
  refine ⟨h1, h2, k1, k2, ?_⟩
  rw [← k3]
  exact ((((hasStrictDerivAt_id v).const_mul e).const_add d).add (h3.const_mul f)).congr_deriv (by simp)

/-- Euler's substitution `y = e x + f R` for `R² = a + c x²` and `e² = c f²`. -/
theorem Laws.euler_even {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (E : RootEdge I)
    {a c e f t : 𝕜} (a0 : a ≠ 0) (c0 : c ≠ 0) (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + c * v ^ 2) 2) :
    e ≠ 0 ∧ ∀ᶠ v in 𝓝 t, I.root (a + c * v ^ 2) 2 ^ 2 = a + c * v ^ 2 ∧ I.root (a + c * v ^ 2) 2 ≠ 0 ∧
      e * v + f * I.root (a + c * v ^ 2) 2 ≠ 0 ∧
      a * f ^ 2 + (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) ∧
      -1 * a * f ^ 2 + (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 = 2 * e * v * (e * v + f * I.root (a + c * v ^ 2) 2) ∧
      HasStrictDerivAt (fun w => e * w + f * I.root (a + c * w ^ 2) 2)
        (e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹) v := by
  have e0 : e ≠ 0 := fun h => mul_ne_zero c0 (pow_ne_zero 2 f0) (by rw [h] at he; linear_combination -he)
  refine ⟨e0, ?_⟩
  have h' : ∀ᶠ v in 𝓝 t, I.rootDefined (a + 0 * v + c * v ^ 2) 2 := by simpa using h
  filter_upwards [L.euler_shift E (d := 0) (by simpa using ⟨a0, c0⟩) he f0 h'] with v ⟨h1, h2, h3, h4, h5⟩
  simp only [zero_mul, add_zero, zero_add, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2 h3 h4 h5
  have y0 := right_ne_zero_of_mul h3
  refine ⟨h1, h2, y0, ?_, ?_, h5.congr_deriv ?_⟩
  · linear_combination f ^ 2 * h1 + (-v ^ 2) * he - 2 * f ^ 2 * h1 + 2 * v ^ 2 * he
  · linear_combination f ^ 2 * h1 - v ^ 2 * he
  · field_simp

end OSR.Toolkit
