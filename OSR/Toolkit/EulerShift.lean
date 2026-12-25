module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.EulerSubstitutions

@[expose] public section

/-!
# Euler's substitution `y = d + e x + f √(a + b x + c x²)`

`euler_shift` and `eventually_hasStrictDerivAt_euler_substitution_even` give the derivative of `y` and the numerator of the new integrand for `e² = c f²`.
The `_varying` versions allow a discriminant that is 0, and leave out the points near which `y` is constant.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Euler's substitution `y = d + e x + f R` for `R² = a + b x + c x²` and `e² = c f²`: with
`W = -2 d e + b f² + 2 e y`, the derivative of `y` is `W/(2 f R)`, and the numerator of the new integrand is `f R W`. -/
theorem euler_substitution_sqrt_quadratic {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d e f x R : 𝕜} (hd : b ^ 2 + -1 * 4 * a * c ≠ 0)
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
/-- `euler_substitution_sqrt_quadratic` for the root of a quadratic polynomial, near a point where the root has a value. -/
theorem InterpretationLaws.eventually_hasStrictDerivAt_euler_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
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
  obtain ⟨h1, h2, h3⟩ := hasStrictDerivAt_root_quadratic L E (fun h => hd (by linear_combination h)) hv
  obtain ⟨k1, k2, k3⟩ := euler_substitution_sqrt_quadratic (d := d) hd he f0 h1 h2
  refine ⟨h1, h2, k1, k2, ?_⟩
  rw [← k3]
  exact ((((hasStrictDerivAt_id v).const_mul e).const_add d).add (h3.const_mul f)).congr_deriv (by simp)

/-- Euler's substitution `y = e x + f R` for `R² = a + c x²` and `e² = c f²`. -/
theorem InterpretationLaws.eventually_hasStrictDerivAt_euler_substitution_even {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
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
  filter_upwards [L.eventually_hasStrictDerivAt_euler_substitution E (d := 0) (by simpa using ⟨a0, c0⟩) he f0 h'] with v ⟨h1, h2, h3, h4, h5⟩
  simp only [zero_mul, add_zero, zero_add, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2 h3 h4 h5
  have y0 := right_ne_zero_of_mul h3
  refine ⟨h1, h2, y0, ?_, ?_, h5.congr_deriv ?_⟩
  · linear_combination f ^ 2 * h1 + (-v ^ 2) * he - 2 * f ^ 2 * h1 + 2 * v ^ 2 * he
  · linear_combination f ^ 2 * h1 - v ^ 2 * he
  · field_simp

/-- `InterpretationLaws.eventually_hasStrictDerivAt_euler_substitution` for every discriminant, where `W = -2 d e + b f² + 2 e y` is not `0`. -/
theorem InterpretationLaws.euler_shift_of_derivative_factor_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
    {a b c d e f t : 𝕜} (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2 ∧
      -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) ≠ 0) :
    ∀ᶠ v in 𝓝 t, I.root (a + b * v + c * v ^ 2) 2 ^ 2 = a + b * v + c * v ^ 2 ∧ I.root (a + b * v + c * v ^ 2) 2 ≠ 0 ∧
      -2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) ≠ 0 ∧
      d ^ 2 * e + -1 * (b * d + -1 * a * e) * f ^ 2 +
        -1 * (2 * d * e + -1 * b * f ^ 2) * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) +
        e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2) ^ 2 = f * I.root (a + b * v + c * v ^ 2) 2 *
          (-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) ∧
      HasStrictDerivAt (fun w => d + e * w + f * I.root (a + b * w + c * w ^ 2) 2)
        ((-2 * d * e + b * f ^ 2 + 2 * e * (d + e * v + f * I.root (a + b * v + c * v ^ 2) 2)) *
          (2 * f * I.root (a + b * v + c * v ^ 2) 2)⁻¹) v := by
  by_cases hd : b ^ 2 + -1 * 4 * a * c ≠ 0
  · exact L.eventually_hasStrictDerivAt_euler_substitution E hd he f0 (h.mono fun v h => h.1)
  rw [not_not] at hd
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨h1, h2⟩ := hv.self_of_nhds
  have h3 := L.root_sq _ h1
  have h4 : I.root (a + b * v + c * v ^ 2) 2 ≠ 0 := fun h0 => h2 (by
    rw [h0] at h3 ⊢
    have : (b + 2 * c * v) ^ 2 = 0 := by linear_combination hd - 4 * c * h3
    linear_combination f ^ 2 * (pow_eq_zero_iff two_ne_zero).1 this + 2 * v * he)
  have h5 : a + b * v + c * v ^ 2 ≠ 0 := fun h => h4 (pow_eq_zero_iff two_ne_zero |>.1 (h3.trans h))
  have hq : HasStrictDerivAt (fun v : 𝕜 => a + b * v + c * v ^ 2) (b + 2 * c * v) v := by
    have := ((hasStrictDerivAt_id v).const_mul b).const_add a |>.add (((hasStrictDerivAt_id v).fun_pow 2).const_mul c)
    exact this.congr_deriv (by simp; ring)
  have hr : HasStrictDerivAt (fun u => I.root u 2)
      (2⁻¹ * (I.root (a + b * v + c * v ^ 2) 2 * (a + b * v + c * v ^ 2)⁻¹)) (a + b * v + c * v ^ 2) := by
    have k := L.hasDerivAt_root_comp (hasDerivAt_id' (a + b * v + c * v ^ 2)) h1 h5
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => 2⁻¹ * (I.root u 2 * u⁻¹)) ?_
      (continuousAt_const.mul (k.1.continuousAt.mul (continuousAt_id.inv₀ h5)))
    filter_upwards [k.2, eventually_ne_nhds h5] with u k1 k2
    simpa using (L.hasDerivAt_root_comp (hasDerivAt_id' u) k1 k2).1
  refine ⟨h3, h4, h2, by linear_combination (-e * f ^ 2) * h3 + (e * v ^ 2) * he, ?_⟩
  refine ((((hasStrictDerivAt_id v).const_mul e).const_add d).add ((hr.comp v hq).const_mul f)).congr_deriv ?_
  generalize I.root (a + b * v + c * v ^ 2) 2 = R at *
  rw [← h3]
  field_simp
  linear_combination (-2 * v) * he

/-- `InterpretationLaws.eventually_hasStrictDerivAt_euler_substitution_even` for every `a`, where `Y = e x + f R` is not `0`. -/
theorem InterpretationLaws.euler_even_of_substitution_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
    {a c e f t : 𝕜} (c0 : c ≠ 0) (he : e ^ 2 + -1 * c * f ^ 2 = 0) (f0 : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (a + c * v ^ 2) 2 ∧ e * v + f * I.root (a + c * v ^ 2) 2 ≠ 0) :
    e ≠ 0 ∧ ∀ᶠ v in 𝓝 t, I.root (a + c * v ^ 2) 2 ^ 2 = a + c * v ^ 2 ∧ I.root (a + c * v ^ 2) 2 ≠ 0 ∧
      e * v + f * I.root (a + c * v ^ 2) 2 ≠ 0 ∧
      a * f ^ 2 + (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 =
        2 * f * I.root (a + c * v ^ 2) 2 * (e * v + f * I.root (a + c * v ^ 2) 2) ∧
      -1 * a * f ^ 2 + (e * v + f * I.root (a + c * v ^ 2) 2) ^ 2 = 2 * e * v * (e * v + f * I.root (a + c * v ^ 2) 2) ∧
      HasStrictDerivAt (fun w => e * w + f * I.root (a + c * w ^ 2) 2)
        (e * (e * v + f * I.root (a + c * v ^ 2) 2) * (f * I.root (a + c * v ^ 2) 2)⁻¹) v := by
  have e0 : e ≠ 0 := fun h => mul_ne_zero c0 (pow_ne_zero 2 f0) (by rw [h] at he; linear_combination -he)
  refine ⟨e0, ?_⟩
  have h' : ∀ᶠ v in 𝓝 t, I.rootDefined (a + 0 * v + c * v ^ 2) 2 ∧
      -2 * 0 * e + 0 * f ^ 2 + 2 * e * (0 + e * v + f * I.root (a + 0 * v + c * v ^ 2) 2) ≠ 0 := by simpa [e0] using h
  filter_upwards [L.euler_shift_of_derivative_factor_ne_zero E (d := 0) he f0 h', h] with v ⟨h1, h2, h3, h4, h5⟩ ⟨_, y0⟩
  simp only [zero_mul, add_zero, zero_add, mul_zero] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, y0, ?_, ?_, h5.congr_deriv ?_⟩
  · linear_combination f ^ 2 * h1 + (-v ^ 2) * he - 2 * f ^ 2 * h1 + 2 * v ^ 2 * he
  · linear_combination f ^ 2 * h1 - v ^ 2 * he
  · field_simp

end OSR.Toolkit
