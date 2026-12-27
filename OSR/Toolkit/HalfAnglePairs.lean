module

public import OSR.Toolkit.HalfPowerLaws

@[expose] public section

/-! # Integrals of powers of a linear expression in an angle, from the sine and cosine of half of it. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ### The common part -/

/-- `p` and `q` are half-angle functions of `θ` near `t`, with `p² = e d x²`, `θ' = f d x / (p q)`,
and `q' = σ p θ'`. -/
structure HalfAnglePairLaws (I : FieldInterpretation 𝕜) (e f σ d t : 𝕜) (θ p q : 𝕜 → 𝕜) : Prop where
  t_ne : t ≠ 0
  d_ne : d ≠ 0
  e_ne : e ≠ 0
  p_ne : p t ≠ 0
  q_ne : q t ≠ 0
  near : ∀ᶠ v in 𝓝 t, p v ^ 2 = e * d * v ^ 2
  dθ : ∀ᶠ v in 𝓝 t, HasDerivAt θ (f * d * v * (p v * q v)⁻¹) v
  dp : HasDerivAt p (p t * t⁻¹) t
  dq : HasDerivAt q (σ * p t * (f * d * t * (p t * q t)⁻¹)) t

namespace HalfAnglePairLaws

variable {e f σ d t a b g h R' : 𝕜} {θ p q R G : 𝕜 → 𝕜}

theorem p_sq_eq (H : HalfAnglePairLaws I e f σ d t θ p q) : p t ^ 2 = e * d * t ^ 2 := H.near.self_of_nhds

theorem eventually_variable_ne_zero (H : HalfAnglePairLaws I e f σ d t θ p q) : ∀ᶠ v in 𝓝 t, v ≠ 0 :=
  eventually_ne_nhds H.t_ne

theorem eventually_p_ne_zero (H : HalfAnglePairLaws I e f σ d t θ p q) : ∀ᶠ v in 𝓝 t, p v ≠ 0 :=
  H.dp.continuousAt.eventually_ne H.p_ne

/-- `x/p` is a multiple of `p/x`. -/
theorem eventually_div_p_eq_mul_p_div (H : HalfAnglePairLaws I e f σ d t θ p q) :
    ∀ᶠ v in 𝓝 t, v * (p v)⁻¹ = (e * d)⁻¹ * (p v * v⁻¹) := by
  filter_upwards [H.near, H.eventually_variable_ne_zero, H.eventually_p_ne_zero] with v h1 h2 h3
  have h4 := H.d_ne
  have h5 := H.e_ne
  field_simp
  linear_combination -h1

theorem hasDerivAt_p_div_zero (H : HalfAnglePairLaws I e f σ d t θ p q) : HasDerivAt (fun v => p v * v⁻¹) 0 t :=
  (H.dp.fun_mul (hasDerivAt_inv H.t_ne)).congr_deriv (by have := H.t_ne; field_simp; ring)

/-- `u = a + b θ`. -/
theorem hasDerivAt_linear_in_angle (H : HalfAnglePairLaws I e f σ d t θ p q) :
    HasDerivAt (fun v => a + b * θ v) (b * (f * d * t * (p t * q t)⁻¹)) t :=
  (H.dθ.self_of_nhds.const_mul b).const_add a

theorem linear_in_angle_ne_zero (C : HalfPowerDerivativeLaws I P) (H : HalfAnglePairLaws I e f σ d t θ p q) (hb : b ≠ 0) (hf : f ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * θ v) 2) : a + b * θ t ≠ 0 :=
  C.radicand_ne (fun v => a + b * θ v) (fun v => b * (f * d * v * (p v * q v)⁻¹)) t
    (H.dθ.mono fun _ h => (h.const_mul b).const_add a) hu
    (mul_ne_zero hb (mul_ne_zero (mul_ne_zero (mul_ne_zero hf H.d_ne) H.t_ne)
      (inv_ne_zero (mul_ne_zero H.p_ne H.q_ne))))

theorem hasDerivAt_root_linear (C : HalfPowerDerivativeLaws I P) (H : HalfAnglePairLaws I e f σ d t θ p q)
    (hu : I.rootDefined (a + b * θ t) 2) (h0 : a + b * θ t ≠ 0) :
    HasDerivAt (fun v => I.root (a + b * θ v) 2)
      (2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ * (b * (f * d * t * (p t * q t)⁻¹))) t :=
  HasDerivAt.comp t (h₂ := fun w => I.root w 2) (h := fun v => a + b * θ v)
    (C.inv.root _ hu h0) H.hasDerivAt_linear_in_angle

/-- `∫ √u`. -/
theorem hasDerivAt_antiderivative_root (H : HalfAnglePairLaws I e f σ d t θ p q) (hR : HasDerivAt R R' t)
    (hG : HasDerivAt G (g * (R' * p t)) t) (hg : g * (e * d) = -1) :
    HasDerivAt (fun v => v * R v + p v * v⁻¹ * G v) (R t) t := by
  refine (((hasDerivAt_id' t).fun_mul hR).fun_add (H.hasDerivAt_p_div_zero.fun_mul hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_sq_eq
  field_simp
  linear_combination R' * g * h2 + R' * t ^ 2 * hg

/-- `∫ 1/√u`. -/
theorem hasDerivAt_antiderivative_inv_root (C : HalfPowerDerivativeLaws I P) (H : HalfAnglePairLaws I e f σ d t θ p q) {r : 𝕜} (hr : r ≠ 0)
    (hG : HasDerivAt G (g * (2⁻¹ * r⁻¹ * (b * (f * d * t * (p t * q t)⁻¹)) * q t)) t)
    (hg : g * (b * f * d) = 2) : HasDerivAt (fun v => p v * v⁻¹ * G v) r⁻¹ t := by
  refine (H.hasDerivAt_p_div_zero.fun_mul hG).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  have h4 := two_ne_zero_of_laws C
  field_simp
  linear_combination hg

/-- `∫ u^(-3/2)`. -/
theorem hasDerivAt_antiderivative_inv_three_halves (C : HalfPowerDerivativeLaws I P) (H : HalfAnglePairLaws I e f σ d t θ p q) (hb : b ≠ 0)
    (hu : I.rootDefined (a + b * θ t) 2) (h0 : a + b * θ t ≠ 0)
    (hG : HasDerivAt G (g * (2⁻¹ * (I.root (a + b * θ t) 2)⁻¹ *
      (b * (f * d * t * (p t * q t)⁻¹)) * p t)) t)
    (hg : g * b = -(2 * h * σ)) (hh : h * (b * f * d) = -2) :
    HasDerivAt (fun v => p v * v⁻¹ * (h * (q v * (I.root (a + b * θ v) 2)⁻¹) + G v))
      ((a + b * θ t) * I.root (a + b * θ t) 2)⁻¹ t := by
  have hr := C.inv.root_ne_zero hu h0
  have h5 := C.inv.root_sq _ hu
  refine (H.hasDerivAt_p_div_zero.fun_mul ((((H.dq.fun_mul ((H.hasDerivAt_root_linear C hu h0).fun_inv hr)).const_mul h)).fun_add
    hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  have h4 := two_ne_zero_of_laws C
  generalize I.root (a + b * θ t) 2 = r at *
  rw [← h5] at h0 ⊢
  obtain rfl : g = -(2 * h * σ) * b⁻¹ := by rw [← hg]; field_simp
  field_simp
  linear_combination -q t * hh

/-- `∫ 1/u`. -/
theorem hasDerivAt_antiderivative_inv (H : HalfAnglePairLaws I e f σ d t θ p q) {u : 𝕜} (hu : u ≠ 0)
    (hG : HasDerivAt G (g * (b * (f * d * t * (p t * q t)⁻¹) * u⁻¹ * q t)) t)
    (hg : g * (b * f * d) = 1) : HasDerivAt (fun v => p v * v⁻¹ * G v) u⁻¹ t := by
  refine (H.hasDerivAt_p_div_zero.fun_mul hG).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  field_simp
  linear_combination hg

/-- `∫ 1/u²`. -/
theorem hasDerivAt_antiderivative_inv_sq (H : HalfAnglePairLaws I e f σ d t θ p q) (h0 : a + b * θ t ≠ 0)
    (hG : HasDerivAt G (g * (b * (f * d * t * (p t * q t)⁻¹) * (a + b * θ t)⁻¹ * p t)) t)
    (hg : g * b = -(h * σ)) (hh : h * (b * f * d) = -1) :
    HasDerivAt (fun v => p v * v⁻¹ * (h * (q v * (a + b * θ v)⁻¹) + G v))
      ((a + b * θ t) ^ 2)⁻¹ t := by
  refine (H.hasDerivAt_p_div_zero.fun_mul ((((H.dq.fun_mul (H.hasDerivAt_linear_in_angle.fun_inv h0)).const_mul h)).fun_add
    hG)).congr_deriv ?_
  have h1 := H.t_ne
  have h2 := H.p_ne
  have h3 := H.q_ne
  generalize a + b * θ t = u at *
  field_simp
  linear_combination (f * d * u * p t) * hg - q t * hh

end HalfAnglePairLaws

/-! ### Combinations that depend on the half angle alone -/

section combinations

variable {a b c k t x K A X u' : 𝕜} {u G₁ G₂ Ci Si Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

theorem pow_four_eq (K : PowerDerivativeLaws I P) (u : 𝕜) : P.pow u 4 = u ^ 4 := by
  simpa using K.pow_int u 4

theorem hasDerivAt_const_mul_of_factorization {G : 𝕜 → 𝕜} {g l m y : 𝕜} (h : HasDerivAt G (m * K * y) t) (hk : l * m = g) :
    HasDerivAt (fun v => l * G v) (g * (K * y)) t :=
  (h.const_mul l).congr_deriv (by rw [← hk]; ring)

theorem hasDerivAt_const_mul_of_eq {G : 𝕜 → 𝕜} {g l y : 𝕜} (h : HasDerivAt G (K * y) t) (hk : l = g) :
    HasDerivAt (fun v => l * G v) (g * (K * y)) t := hk ▸ h.const_mul l

theorem inv_neg_mul_of_sq_eq_one {d : 𝕜} (hc : c ^ 2 = 1) (hd : d ≠ 0) : (-c * d)⁻¹ = -(c * d⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp
  linear_combination hc

/-- `x / (√(2 e d x²) √2)` is a multiple of `p/x`. -/
theorem HalfAnglePairLaws.div_root_mul_root_two_eq (C : HalfPowerDerivativeLaws I P) {e d w v pv : 𝕜} (h : I.root w 2 = I.root 2 2 * pv)
    (hf : v * pv⁻¹ = (e * d)⁻¹ * (pv * v⁻¹)) :
    v * ((I.root w 2)⁻¹ * (I.root 2 2)⁻¹) = 2⁻¹ * (e * d)⁻¹ * (pv * v⁻¹) := by
  have h2 := C.inv.root_sq _ (C.root_pos _ C.two_pos).1
  have h3 : (I.root 2 2)⁻¹ * (I.root 2 2)⁻¹ = 2⁻¹ := by rw [← mul_inv, ← pow_two, h2]
  rw [h, mul_inv]
  linear_combination (v * pv⁻¹) * h3 + 2⁻¹ * hf

end combinations

end OSR.Toolkit
