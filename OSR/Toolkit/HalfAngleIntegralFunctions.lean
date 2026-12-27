module

public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions

@[expose] public section

/-! # Error functions, Fresnel integrals, and sine and cosine integrals at half angles. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ### The special functions -/

section special

variable {a b c k m t x R' u' : 𝕜} {R u G GE GEi GS GC : 𝕜 → 𝕜} {D : Set 𝕜} {f : 𝕜 → 𝕜}
  {s : OpenMathSymbol}

/-- `√(π/2) · 2/√π · 1/√(2 b) = 1/√b`. -/
theorem HalfPowerDerivativeLaws.erf_constant_factor_eq_inv_root (C : HalfPowerDerivativeLaws I P) (hb : I.lt 0 b) :
    I.root (I.pi * 2⁻¹) 2 * (2 * (I.root I.pi 2)⁻¹ * (I.root (2 * b) 2)⁻¹) = (I.root b 2)⁻¹ := by
  have h2 := C.two_pos
  have h2' := HalfAnglePairLaws.two_ne_zero_of_laws C
  have h1 : I.lt 0 1 := by have := (C.sign.lt_int 0 1).2 (by norm_num); simpa using this
  have r2 := (C.root_pos _ h2).2
  have r1 : I.root 1 2 = 1 := by
    have := C.root_mul 2 1 h2 h1
    rw [mul_one] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right r2
  have r3 : I.root 2⁻¹ 2 = (I.root 2 2)⁻¹ := by
    have := C.root_mul 2 2⁻¹ h2 (C.pos.inv _ h2)
    rw [mul_inv_cancel₀ h2', r1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  rw [C.root_mul _ _ C.pi_pos (C.pos.inv _ h2), C.root_mul _ _ h2 hb, r3]
  have r4 := C.sign.rootPi_ne
  have r5 := (C.root_pos _ hb).2
  have r6 := C.inv.root_sq _ (C.root_pos _ h2).1
  field_simp
  linear_combination -r6

theorem linear_mul_inv_two_mul_eq_add_half (hb : b ≠ 0) :
    (a + b * x) * (b⁻¹ * 2⁻¹) = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
  field_simp

/-- The `Erfi` and `Erf` terms, for `R = √(a + b x)`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_erfi_erf_root_linear (C : HalfPowerDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE) (hEi : ErfiHeadHasItsMeaning I GEi)
    (hb : I.lt 0 b) (hR : HasDerivAt R R' t) (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GEi (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) + I.fn .sinh (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GE (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) - I.fn .sinh (x * 2⁻¹))) t := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have hb0 := C.lt_ne _ hb
  have hz : (R t * (I.root (2 * b) 2)⁻¹) ^ 2 = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
    rw [mul_pow, inv_pow, hs, C.inv.root_sq _ (C.root_pos _ (C.pos.mul _ _ C.two_pos hb)).1,
      mul_inv, mul_comm 2⁻¹, linear_mul_inv_two_mul_eq_add_half hb0]
  have d1 := (hEi.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  have d2 := (hE.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  rw [hz, C.fn.exp_add] at d1 d2
  have e1 := C.fn.exp_ne (a * (b⁻¹ * 2⁻¹))
  have e2 := C.fn.exp_ne (x * 2⁻¹)
  have hk := C.erf_constant_factor_eq_inv_root hb
  simp only [C.fn.cosh_exp, C.fn.sinh_exp] at d1 d2 ⊢
  generalize I.exp (a * (b⁻¹ * 2⁻¹)) = A at *
  generalize I.exp (x * 2⁻¹) = X at *
  constructor
  · refine d1.congr_deriv ?_
    rw [← hk]; field_simp; ring
  · refine d2.congr_deriv ?_
    rw [← hk]; field_simp; ring

/-- `cos (c z)` and `sin (c z)` for `c = ±1`. -/
theorem HalfPowerDerivativeLaws.cos_sin_mul_of_sq_eq_one (C : HalfPowerDerivativeLaws I P) (hc : c ^ 2 = 1) (z : 𝕜) :
    I.cos (c * z) = I.cos z ∧ I.sin (c * z) = c * I.sin z := by
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl
  · simp
  · simp [C.sign.cos_neg, C.sign.sin_neg]

/-- The `FresnelC` and `FresnelS` terms, for `R = √(a + b x)`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_fresnelC_fresnelS_root_linear (C : HalfPowerDerivativeLaws I P) (hS : FresnelSHeadHasItsMeaning I GS) (hC : FresnelCHeadHasItsMeaning I GC)
    (hb : b ≠ 0) (hc : c ^ 2 = 1) (hm : I.pi * m ^ 2 = c * b⁻¹) (hR : HasDerivAt R R' t)
    (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => GC (m * R v)) (m * R' *
      (I.cos (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) - I.sin (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => GS (m * R v)) (m * R' * (c *
      (I.sin (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) +
        I.cos (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹)))) t := by
  have hz : I.pi * 2⁻¹ * (m * R t) ^ 2 = c * (a * (b⁻¹ * 2⁻¹) + x * 2⁻¹) := by
    rw [mul_pow, hs, ← linear_mul_inv_two_mul_eq_add_half hb]
    linear_combination 2⁻¹ * (a + b * x) * hm
  have d1 := hC.comp (hR.const_mul m)
  have d2 := hS.comp (hR.const_mul m)
  rw [hz] at d1 d2
  rw [(C.cos_sin_mul_of_sq_eq_one hc _).1, C.fn.cos_add] at d1
  rw [(C.cos_sin_mul_of_sq_eq_one hc _).2, C.fn.sin_add] at d2
  exact ⟨d1.congr_deriv (by ring), d2.congr_deriv (by ring)⟩

/-- A function `G` with `G'(z) = f(z)/z` at a multiple of `u`. -/
theorem IntegralFunctionDerivativeLaws.hasDerivAt_comp_mul_const (ic : IntegralFunctionDerivativeLaws I s G f D)
    (hu : HasDerivAt u u' t) (hz : u t * k ∈ D) (h0 : u t ≠ 0) (hk : k ≠ 0) :
    HasDerivAt (fun v => G (u v * k)) (u' * (u t)⁻¹ * f (u t * k)) t := by
  obtain ⟨G', h1, h2⟩ := ic.deriv _ hz
  refine (h1.comp t (hu.mul_const k)).congr_deriv ?_
  rw [← h2]
  field_simp

theorem HalfPowerDerivativeLaws.cosh_add_eq (C : HalfPowerDerivativeLaws I P) (u v : 𝕜) : I.fn .cosh (u + v) =
    I.fn .cosh u * I.fn .cosh v + I.fn .sinh u * I.fn .sinh v := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have e1 := C.fn.exp_ne u
  have e2 := C.fn.exp_ne v
  simp only [C.fn.cosh_exp, C.fn.sinh_exp, C.fn.exp_add]
  field_simp
  ring

theorem HalfPowerDerivativeLaws.sinh_add (C : HalfPowerDerivativeLaws I P) (u v : 𝕜) : I.fn .sinh (u + v) =
    I.fn .sinh u * I.fn .cosh v + I.fn .cosh u * I.fn .sinh v := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have e1 := C.fn.exp_ne u
  have e2 := C.fn.exp_ne v
  simp only [C.fn.cosh_exp, C.fn.sinh_exp, C.fn.exp_add]
  field_simp
  ring

end special

/-! ### Combinations that depend on the half angle alone -/

section combinations

variable {a b c k t x K A X u' : 𝕜} {u G₁ G₂ Ci Si Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- From `cos (c (A + X))` and `sin (c (A + X))` with `c = ±1` back to `X`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_shifted_trig_combinations_of_sign (C : HalfPowerDerivativeLaws I P) (hc : c ^ 2 = 1)
    (h1 : HasDerivAt G₁ (K * (I.cos A * I.cos X - I.sin A * I.sin X)) t)
    (h2 : HasDerivAt G₂ (K * (c * (I.sin A * I.cos X + I.cos A * I.sin X))) t) :
    HasDerivAt (fun v => (I.cos A + c * I.sin A) * G₁ v - (I.cos A - c * I.sin A) * G₂ v)
      (K * (I.cos X + -(c * I.sin X))) t ∧
    HasDerivAt (fun v => (I.cos A - c * I.sin A) * G₁ v + (I.cos A + c * I.sin A) * G₂ v)
      (K * (I.cos X + c * I.sin X)) t := by
  have h := C.fn.sq A
  constructor
  · refine ((h1.const_mul _).fun_sub (h2.const_mul _)).congr_deriv ?_
    linear_combination K * (I.cos X - c * I.sin X) * h +
      K * I.sin A * (I.sin A * I.cos X + I.cos A * I.sin X) * hc
  · refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
    linear_combination K * (I.cos X + c * I.sin X) * h +
      K * I.sin A * (I.sin A * I.cos X + I.cos A * I.sin X) * hc

/-- The same for `c = 1`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_shifted_trig_combinations (C : HalfPowerDerivativeLaws I P)
    (h1 : HasDerivAt G₁ (K * (I.cos A * I.cos X - I.sin A * I.sin X)) t)
    (h2 : HasDerivAt G₂ (K * (1 * (I.sin A * I.cos X + I.cos A * I.sin X))) t) :
    HasDerivAt (fun v => I.cos A * G₁ v + I.sin A * G₂ v) (K * I.cos X) t ∧
    HasDerivAt (fun v => I.cos A * G₂ v - I.sin A * G₁ v) (K * I.sin X) t := by
  have h := C.fn.sq A
  constructor
  · refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
    linear_combination K * I.cos X * h
  · refine ((h2.const_mul _).fun_sub (h1.const_mul _)).congr_deriv ?_
    linear_combination K * I.sin X * h

/-- The `CosIntegral` and `SinIntegral` terms at `c (a + b x)/(2 b)` with `c = ±1`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_cosIntegral_sinIntegral_linear (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hb : b ≠ 0) (hc : c ^ 2 = 1) (hu : HasDerivAt u u' t) (hx : u t = a + b * x)
    (h0 : u t ≠ 0) (hD : u t * (c * (b⁻¹ * 2⁻¹)) ∈ DC) :
    HasDerivAt (fun v => Ci (u v * (c * (b⁻¹ * 2⁻¹)))) (u' * (u t)⁻¹ *
      (I.cos (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) - I.sin (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => Si (u v * (c * (b⁻¹ * 2⁻¹)))) (u' * (u t)⁻¹ * (c *
      (I.sin (a * (b⁻¹ * 2⁻¹)) * I.cos (x * 2⁻¹) +
        I.cos (a * (b⁻¹ * 2⁻¹)) * I.sin (x * 2⁻¹)))) t := by
  have hk : c * (b⁻¹ * 2⁻¹) ≠ 0 := mul_ne_zero (by rintro rfl; simp at hc)
    (mul_ne_zero (inv_ne_zero hb) (inv_ne_zero (HalfAnglePairLaws.two_ne_zero_of_laws C)))
  have h1 := ci.hasDerivAt_comp_mul_const hu hD h0 hk
  have h2 := si.hasDerivAt_comp_mul_const hu (hDS _) h0 hk
  have hz : u t * (c * (b⁻¹ * 2⁻¹)) = c * (a * (b⁻¹ * 2⁻¹) + x * 2⁻¹) := by
    rw [← linear_mul_inv_two_mul_eq_add_half hb, hx]; ring
  rw [hz] at h1 h2
  rw [(C.cos_sin_mul_of_sq_eq_one hc _).1, C.fn.cos_add] at h1
  rw [(C.cos_sin_mul_of_sq_eq_one hc _).2, C.fn.sin_add] at h2
  exact ⟨h1, h2⟩

/-- The `CoshIntegral` and `SinhIntegral` terms at `(a + b x)/(2 b)`. -/
theorem HalfPowerDerivativeLaws.hasDerivAt_coshIntegral_sinhIntegral_combinations (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (hb : b ≠ 0) (hu : HasDerivAt u u' t) (hx : u t = a + b * x)
    (h0 : u t ≠ 0) (hD : u t * (b⁻¹ * 2⁻¹) ∈ DC) :
    HasDerivAt (fun v => I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi (u v * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi (u v * (b⁻¹ * 2⁻¹)))
      (u' * (u t)⁻¹ * I.fn .cosh (x * 2⁻¹)) t ∧
    HasDerivAt (fun v => I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi (u v * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi (u v * (b⁻¹ * 2⁻¹)))
      (u' * (u t)⁻¹ * I.fn .sinh (x * 2⁻¹)) t := by
  have hk : b⁻¹ * 2⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hb) (inv_ne_zero (HalfAnglePairLaws.two_ne_zero_of_laws C))
  have h1 := chi.hasDerivAt_comp_mul_const hu hD h0 hk
  have h2 := shi.hasDerivAt_comp_mul_const hu (hDS _) h0 hk
  have h := C.fn.hsq (a * (b⁻¹ * 2⁻¹))
  rw [hx, linear_mul_inv_two_mul_eq_add_half hb, ← hx] at h1 h2
  rw [C.cosh_add_eq] at h1
  rw [C.sinh_add] at h2
  constructor
  · refine ((h1.const_mul _).fun_sub (h2.const_mul _)).congr_deriv ?_
    linear_combination u' * (u t)⁻¹ * I.fn .cosh (x * 2⁻¹) * h
  · refine ((h2.const_mul _).fun_sub (h1.const_mul _)).congr_deriv ?_
    linear_combination u' * (u t)⁻¹ * I.fn .sinh (x * 2⁻¹) * h

/-- The sum and the difference of the two terms of `erf_pair`. -/
theorem hasDerivAt_add_and_sub_erf_terms {c s K : 𝕜} (h1 : HasDerivAt G₁ (k * K * (c + s)) t)
    (h2 : HasDerivAt G₂ (k * K * (c - s)) t) :
    HasDerivAt (fun v => G₁ v + G₂ v) (2 * k * K * c) t ∧
      HasDerivAt (fun v => G₁ v - G₂ v) (2 * k * K * s) t :=
  ⟨(h1.fun_add h2).congr_deriv (by ring), (h1.fun_sub h2).congr_deriv (by ring)⟩

end combinations

end OSR.Toolkit
