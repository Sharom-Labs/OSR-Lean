module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ImaginaryVariable
import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# Powers of trigonometric functions of `a + b ln x` over ℂ

With `X = e^(i d (a + b ln x))` and `w = 1 + ε X²`, a sine or a cosine is `k w / X`, for a constant
`k`. So `(k w / X)^p X^p / w^p` is locally constant, off the branch cuts of `x` and `w`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {S w g : ℂ → ℂ} {w' g' k p t ε a b d : ℂ}

/-- `S^p e^(p g) / w^p` for `S = k w e^(-g)`. -/
theorem hasDerivAt_exponential_quotient_zero (E : HeadInterpretation ℂ) (hw : HasDerivAt w w' t) (hg : HasDerivAt g g' t)
    (hS : ∀ᶠ v in 𝓝 t, S v = k * w v * Complex.exp (-g v))
    (h1 : (PowerExtension.complexWithHeads E).powDefined (S t) p) (h2 : (PowerExtension.complexWithHeads E).powDefined (w t) p) :
    HasDerivAt (fun v => S v ^ p * Complex.exp (p * g v) * (w v ^ p)⁻¹) 0 t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have hwp : w t ^ p ≠ 0 := A.ne_zero _ _ h2
  have hSd := (((hw.const_mul k).fun_mul hg.fun_neg.cexp).congr_of_eventuallyEq hS)
  have e := hS.self_of_nhds
  have d1 : HasDerivAt (fun v => S v ^ p) _ t := K.hasDerivAt_comp_div h1 hSd
  have d2 : HasDerivAt (fun v => w v ^ p) _ t := K.hasDerivAt_comp_div h2 hw
  refine ((d1.fun_mul (hg.const_mul p).cexp).fun_mul (d2.fun_inv hwp)).congr_deriv ?_
  have hE := Complex.exp_ne_zero (-g t)
  have hk : k ≠ 0 := by
    rintro rfl
    simp [e] at hS0
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl]
  rw [e]
  generalize (k * w t * Complex.exp (-g t)) ^ p = U
  generalize w t ^ p = W at *
  generalize Complex.exp (-g t) = Y at *
  generalize Complex.exp (p * g t) = Z at *
  field_simp
  ring

/-- `(1/S)^p w^p / e^(p g)` for `S = k w e^(-g)`. -/
theorem hasDerivAt_pow_mul_pow_mul_exp_eq_zero_of_inv_eq (E : HeadInterpretation ℂ) (hw : HasDerivAt w w' t)
    (hg : HasDerivAt g g' t) (hS : ∀ᶠ v in 𝓝 t, S v = (k * w v * Complex.exp (-g v))⁻¹)
    (h1 : (PowerExtension.complexWithHeads E).powDefined (S t) p) (h2 : (PowerExtension.complexWithHeads E).powDefined (w t) p) :
    HasDerivAt (fun v => S v ^ p * w v ^ p * (Complex.exp (p * g v))⁻¹) 0 t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hS0 := K.ne_zero _ _ h1
  have hw0 := K.ne_zero _ _ h2
  have e := hS.self_of_nhds
  have hk : k ≠ 0 := by
    rintro rfl
    simp [e] at hS0
  have hE := Complex.exp_ne_zero (-g t)
  have hSd := (((hw.const_mul k).fun_mul hg.fun_neg.cexp).fun_inv
    (mul_ne_zero (mul_ne_zero hk hw0) hE)).congr_of_eventuallyEq hS
  have d1 : HasDerivAt (fun v => S v ^ p) _ t := K.hasDerivAt_comp_div h1 hSd
  have d2 : HasDerivAt (fun v => w v ^ p) _ t := K.hasDerivAt_comp_div h2 hw
  refine ((d1.fun_mul d2).fun_mul ((hg.const_mul p).cexp.fun_inv (Complex.exp_ne_zero _))).congr_deriv ?_
  have hZ := Complex.exp_ne_zero (p * g t)
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl]
  rw [e]
  generalize ((k * w t * Complex.exp (-g t))⁻¹) ^ p = U
  generalize w t ^ p = W at *
  generalize Complex.exp (-g t) = Y at *
  generalize Complex.exp (p * g t) = Z at *
  field_simp
  ring

/-- `i d (a + b ln v)`. -/
theorem hasDerivAt_imaginary_log (a b d : ℂ) (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.I * (d * (a + b * Complex.log v))) (Complex.I * (d * (b * t⁻¹))) t :=
  ((((Complex.hasDerivAt_log ht).const_mul b).const_add a).const_mul d).const_mul _

theorem hasDerivAt_one_add_mul_exp_imaginary_log_sq (ε a b d : ℂ) (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => 1 + ε * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2)
      (2 * ε * (Complex.I * (d * (b * t⁻¹))) *
        Complex.exp (Complex.I * (d * (a + b * Complex.log t))) ^ 2) t :=
  ((((hasDerivAt_imaginary_log a b d ht).cexp.fun_pow 2).const_mul ε).const_add 1).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)

/-- The base `w` varies with `x`. -/
theorem hasNonzeroDerivativeNear_one_add_mul_exp_imaginary_log_sq {f : ℂ → ℂ} (hε : ε ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane)
    (h : ∀ v ∈ Complex.slitPlane,
      f v = 1 + ε * Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2) : HasNonzeroDerivativeNear t f :=
  ⟨_, nhdsWithin_le_nhds <| (eventually_eventually_nhds.2 ht).mono fun v hv =>
    have h0 := Complex.slitPlane_ne_zero hv.self_of_nhds
    ⟨(hasDerivAt_one_add_mul_exp_imaginary_log_sq ε a b d hv.self_of_nhds).congr_of_eventuallyEq (hv.mono h),
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hε) (mul_ne_zero Complex.I_ne_zero
        (mul_ne_zero hd (mul_ne_zero hb (inv_ne_zero h0))))) (pow_ne_zero 2 (Complex.exp_ne_zero _))⟩⟩

theorem sin_eq_one_sub_exp_sq_mul_exp_neg (u : ℂ) : Complex.sin u =
    Complex.I / 2 * (1 + -1 * Complex.exp (Complex.I * u) ^ 2) * Complex.exp (-(Complex.I * u)) := by
  have h := Complex.exp_ne_zero (Complex.I * u)
  rw [Complex.sin, neg_mul, mul_comm u, Complex.exp_neg]
  field_simp
  ring

theorem cos_eq_one_add_exp_sq_mul_exp_neg (u : ℂ) : Complex.cos u =
    1 / 2 * (1 + 1 * Complex.exp (Complex.I * u) ^ 2) * Complex.exp (-(Complex.I * u)) := by
  have h := Complex.exp_ne_zero (Complex.I * u)
  rw [Complex.cos, neg_mul, mul_comm u, Complex.exp_neg]
  field_simp
  ring

/-- `e^(2 i a d) x^(2 i b d)`. -/
theorem exp_mul_cpow_eq_exp_imaginary_log_sq (a b d : ℂ) {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) =
      Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ 2 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv), ← Complex.exp_add,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `x^(i b d p)`, up to a constant factor. -/
theorem cpow_imaginary_eq_exp_mul_exp_log (a b d p : ℂ) {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    v ^ (Complex.I * b * d * p) = Complex.exp (-(p * (Complex.I * (d * a)))) *
      Complex.exp (p * (Complex.I * (d * (a + b * Complex.log v)))) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv), ← Complex.exp_add]
  congr 1
  ring

theorem one_add_exp_sq (u : ℂ) : 1 + Complex.exp (Complex.I * u) ^ 2 =
    2 * Complex.cos u * Complex.exp (Complex.I * u) := by
  have h := Complex.exp_ne_zero (Complex.I * u)
  rw [cos_eq_one_add_exp_sq_mul_exp_neg, Complex.exp_neg]
  field_simp

theorem one_sub_exp_sq (u : ℂ) : 1 + -1 * Complex.exp (Complex.I * u) ^ 2 =
    -2 * Complex.I * Complex.sin u * Complex.exp (Complex.I * u) := by
  have h := Complex.exp_ne_zero (Complex.I * u)
  rw [sin_eq_one_sub_exp_sq_mul_exp_neg, Complex.exp_neg]
  field_simp
  linear_combination (1 - Complex.exp (Complex.I * u) ^ 2) * Complex.I_sq

/-- `tan` in terms of `x^(2 i b d)`. -/
theorem tan_eq_powers (a b d : ℂ) {v : ℂ} (hv : v ∈ Complex.slitPlane)
    (h : Complex.cos (d * (a + b * Complex.log v)) ≠ 0) :
    1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) ≠ 0 ∧
    (Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) *
      (1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))⁻¹ =
    Complex.sin (d * (a + b * Complex.log v)) * (Complex.cos (d * (a + b * Complex.log v)))⁻¹ := by
  have h1 := one_add_exp_sq (d * (a + b * Complex.log v))
  have h2 := one_sub_exp_sq (d * (a + b * Complex.log v))
  have h3 := Complex.exp_ne_zero (Complex.I * (d * (a + b * Complex.log v)))
  rw [mul_assoc (-1 * Complex.I), exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv, h1,
    show ∀ z : ℂ, Complex.I + -1 * Complex.I * z = Complex.I * (1 + -1 * z) from fun z => by ring, h2]
  refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero h) h3, ?_⟩
  field_simp
  linear_combination -Complex.sin (d * (a + b * Complex.log v)) * Complex.I_sq

/-- `cot` in terms of `x^(2 i b d)`. -/
theorem cot_eq_powers (a b d : ℂ) {v : ℂ} (hv : v ∈ Complex.slitPlane)
    (h : Complex.sin (d * (a + b * Complex.log v)) ≠ 0) :
    1 + -1 * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) ≠ 0 ∧
    (-1 * Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) *
      (1 + -1 * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d))⁻¹ =
    Complex.cos (d * (a + b * Complex.log v)) * (Complex.sin (d * (a + b * Complex.log v)))⁻¹ := by
  have h1 := one_add_exp_sq (d * (a + b * Complex.log v))
  have h2 := one_sub_exp_sq (d * (a + b * Complex.log v))
  have h3 := Complex.exp_ne_zero (Complex.I * (d * (a + b * Complex.log v)))
  rw [mul_assoc (-1 * Complex.I), mul_assoc (-1 : ℂ) (Complex.exp _), exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv, h2,
    show ∀ z : ℂ, -1 * Complex.I + -1 * Complex.I * z = -1 * Complex.I * (1 + z) from fun z => by ring, h1]
  have h4 := Complex.I_ne_zero
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h) h3, ?_⟩
  field_simp

/-- An integer power of `sec` in terms of powers of `x`. -/
theorem sec_zpow_eq_powers (a b d : ℂ) (k : ℤ) {v : ℂ} (hv : v ∈ Complex.slitPlane)
    (h : Complex.cos (d * (a + b * Complex.log v)) ≠ 0) :
    1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) ≠ 0 ∧
    (2 : ℂ) ^ k * Complex.exp (Complex.I * a * d * k) * (v ^ (Complex.I * b * d * k) *
      ((1 + Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ k)⁻¹) =
    (Complex.cos (d * (a + b * Complex.log v)))⁻¹ ^ k := by
  have h3 := Complex.exp_ne_zero (Complex.I * (d * (a + b * Complex.log v)))
  have h4 : Complex.exp (Complex.I * a * d * k) * v ^ (Complex.I * b * d * k) =
      Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv), ← Complex.exp_add, ← Complex.exp_int_mul]
    congr 1
    ring
  rw [exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv, one_add_exp_sq]
  refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero h) h3, ?_⟩
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = A * (B * C) * D from fun _ _ _ _ => by ring, h4, ← mul_zpow,
    ← inv_zpow, ← mul_zpow]
  congr 1
  field_simp

/-- An integer power of `csc` in terms of powers of `x`. -/
theorem csc_zpow_eq_powers (a b d : ℂ) (k : ℤ) {v : ℂ} (hv : v ∈ Complex.slitPlane)
    (h : Complex.sin (d * (a + b * Complex.log v)) ≠ 0) :
    1 + -1 * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d) ≠ 0 ∧
    (-2 * Complex.I) ^ k * Complex.exp (Complex.I * a * d * k) * (v ^ (Complex.I * b * d * k) *
      ((1 + -1 * Complex.exp (2 * Complex.I * a * d) * v ^ (2 * Complex.I * b * d)) ^ k)⁻¹) =
    (Complex.sin (d * (a + b * Complex.log v)))⁻¹ ^ k := by
  have h3 := Complex.exp_ne_zero (Complex.I * (d * (a + b * Complex.log v)))
  have h5 := Complex.I_ne_zero
  have h4 : Complex.exp (Complex.I * a * d * k) * v ^ (Complex.I * b * d * k) =
      Complex.exp (Complex.I * (d * (a + b * Complex.log v))) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hv), ← Complex.exp_add, ← Complex.exp_int_mul]
    congr 1
    ring
  rw [mul_assoc (-1 : ℂ) (Complex.exp _), exp_mul_cpow_eq_exp_imaginary_log_sq a b d hv, one_sub_exp_sq]
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h5) h) h3, ?_⟩
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = A * (B * C) * D from fun _ _ _ _ => by ring, h4, ← mul_zpow,
    ← inv_zpow, ← mul_zpow]
  congr 1
  field_simp

/-- Where `b d k = j M` for a root `j` of `-1`, the powers `x^(M/k)` and `x^(-M/k)` are exponentials of the angle. -/
theorem exp_mul_cpow_eq_cos_add_sin_of_root (E : HeadInterpretation ℂ) {a b d k M j v : ℂ} (hj : j ^ 2 = -1) (hk : k ≠ 0) (hM : M ≠ 0) (h : b * d * k = j * M)
    (hv : v ∈ Complex.slitPlane) :
    Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) =
        Complex.cos (d * (a + b * Complex.log v)) + j * Complex.sin (d * (a + b * Complex.log v)) ∧
      Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        Complex.cos (d * (a + b * Complex.log v)) - j * Complex.sin (d * (a + b * Complex.log v)) := by
  have L := EulerFormulaLaw.complexWithHeads E
  have h1 : M * k⁻¹ = -(j * (b * d)) := by
    field_simp
    linear_combination j * h + M * hj
  have h2 : b * d * k * M⁻¹ = j := by rw [h, mul_inv_cancel_right₀ hM]
  have v0 := Complex.slitPlane_ne_zero hv
  constructor
  · rw [Complex.cpow_def_of_ne_zero v0, ← Complex.exp_add]
    exact L.exp hj (by linear_combination a * d * h2 - Complex.log v * h1)
  · rw [Complex.cpow_def_of_ne_zero v0, ← Complex.exp_add]
    exact L.exp_neg hj (by linear_combination -a * d * h2 + Complex.log v * h1)

theorem exp_mul_cpow_add_eq_two_mul_cos (E : HeadInterpretation ℂ) {a b d k M v : ℂ} (hk : k ≠ 0) (hM : M ≠ 0)
    (h : b ^ 2 * d ^ 2 * k ^ 2 + M ^ 2 = 0) (hv : v ∈ Complex.slitPlane) :
    Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) +
        -1 * Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        2 * b * d * k * M⁻¹ * Complex.sin (d * (a + b * Complex.log v)) ∧
      Complex.exp (a * b * d ^ 2 * k * M⁻¹) * v ^ (-1 * M * k⁻¹) +
        Complex.exp (-1 * a * b * d ^ 2 * k * M⁻¹) * v ^ (M * k⁻¹) =
        2 * Complex.cos (d * (a + b * Complex.log v)) := by
  have h2 : (b * d * k * M⁻¹) ^ 2 = -1 := by
    field_simp
    linear_combination h
  obtain ⟨h3, h4⟩ := exp_mul_cpow_eq_cos_add_sin_of_root E (a := a) (b := b) (d := d) h2 hk hM (by field_simp) hv
  rw [mul_assoc (-1 : ℂ) (Complex.exp _), h3, h4]
  constructor <;> ring

/-- `R (c x^n)^k / x^(r + k n)` is locally constant if `R` is a constant multiple of `x^r`. -/
theorem hasDerivAt_monomial_quotient_zero (E : HeadInterpretation ℂ) {R : ℂ → ℂ} {R' c n k r s : ℂ} (hR : HasDerivAt R R' t)
    (hR' : R' = r * R t / t) (ht : t ∈ Complex.slitPlane) (hu : c * t ^ n ∈ Complex.slitPlane)
    (hs : s = r + k * n) : HasDerivAt (fun v => R v * (c * v ^ n) ^ k * (v ^ s)⁻¹) 0 t := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have t0 := Complex.slitPlane_ne_zero ht
  have u0 := Complex.slitPlane_ne_zero hu
  have h1 : (PowerExtension.complexWithHeads E).powDefined t n := .inl ht
  have h2 : (PowerExtension.complexWithHeads E).powDefined (c * t ^ n) k := .inl hu
  have h3 : (PowerExtension.complexWithHeads E).powDefined t s := .inl ht
  have hX : t ^ s ≠ 0 := (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ h3
  have d1 := K.hasDerivAt_comp_div (f := fun v => c * v ^ n) h2 ((K.hasDerivAt_pow_div h1).const_mul c)
  refine ((hR.fun_mul d1).fun_mul ((K.hasDerivAt_pow_div h3).fun_inv hX)).congr_deriv ?_
  subst hR' hs
  simp only [show ∀ u q, (PowerExtension.complexWithHeads E).pow u q = u ^ q from fun _ _ => rfl] at hX ⊢
  have hc := left_ne_zero_of_mul u0
  have hn := right_ne_zero_of_mul u0
  generalize t ^ (r + k * n) = X at *
  generalize (c * t ^ n) ^ k = Y at *
  generalize t ^ n = Z at *
  field_simp
  ring

/-- `e^(i a d) u^(i b d)` and `e^(-i a d) u^(-i b d)` in terms of the angle `d (a + b ln u)`. -/
theorem exp_mul_cpow_imaginary (E : HeadInterpretation ℂ) (a b d : ℂ) {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    Complex.exp (-(Complex.I * a * d)) * u ^ (-(Complex.I * b * d)) =
        Complex.cos (d * (a + b * Complex.log u)) - Complex.I * Complex.sin (d * (a + b * Complex.log u)) ∧
      Complex.exp (Complex.I * a * d) * u ^ (Complex.I * b * d) =
        Complex.cos (d * (a + b * Complex.log u)) + Complex.I * Complex.sin (d * (a + b * Complex.log u)) := by
  have L := EulerFormulaLaw.complexWithHeads E
  have u0 := Complex.slitPlane_ne_zero hu
  constructor
  · rw [Complex.cpow_def_of_ne_zero u0, ← Complex.exp_add]
    exact L.exp_neg Complex.I_sq (by ring)
  · rw [Complex.cpow_def_of_ne_zero u0, ← Complex.exp_add]
    exact L.exp Complex.I_sq (by ring)

end OSR.Toolkit
