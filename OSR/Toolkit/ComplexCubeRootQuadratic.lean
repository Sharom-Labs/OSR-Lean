module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.ExcludedPoints

/-!
# Antiderivatives of `(a + b x²)^(-1/3) (c + d x²)⁻¹` over ℂ

For `b c = -3 a d` and `b c = 9 a d`, with the printed inverse tangents, off their branch cuts.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The four slopes in the rules with `c = -3 a d/b`, for `S³ = 1 + M` and `B³ = 2`. -/
theorem cube_root_slopes_sum_minus_three {S B y m : ℂ} (hB : B ^ 3 = 2) (hy : 3 * S ^ 2 * y = 2 * (S ^ 3 - 1)) (S0 : S ≠ 0) (h4 : S ^ 3 - 4 ≠ 0) :
    S - B ^ 2 ≠ 0 ∧ S ^ 2 + B ^ 2 * S + 2 * B ≠ 0 ∧
    -m * (S ^ 3 - 4)⁻¹ + m * (-(B * y) - (1 - B * S)) * ((S - B ^ 2) ^ 3)⁻¹ + 3⁻¹ * (m * (S ^ 3)⁻¹) -
      m * ((1 + B * S) - B * y) * (S * (S ^ 2 + B ^ 2 * S + 2 * B))⁻¹ = 2 * B ^ 2 * (m * (S * (S ^ 3 - 4))⁻¹) := by
  have f : (S - B ^ 2) * (S ^ 2 + B ^ 2 * S + 2 * B) = S ^ 3 - 4 := by linear_combination (-B * S - 2) * hB
  have f0 : (S - B ^ 2) * (S ^ 2 + B ^ 2 * S + 2 * B) ≠ 0 := by rw [f]; exact h4
  have n1 := left_ne_zero_of_mul f0
  have n2 := right_ne_zero_of_mul f0
  have e2 : (-(B * y) - (1 - B * S)) * ((S - B ^ 2) ^ 3)⁻¹ = (B * S + 1) * (3 * S ^ 2 * (S - B ^ 2))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero 3 n1) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 S0)) n1)]
    linear_combination (B ^ 4 * S + B ^ 3 - 3 * B ^ 2 * S ^ 2 - B * S + 2 + 2 * (S ^ 3 - 1)) * hB + (-B * (S - B ^ 2)) * hy
  have e4 : ((1 + B * S) - B * y) * (S * (S ^ 2 + B ^ 2 * S + 2 * B))⁻¹ =
      (B * S ^ 3 + 3 * S ^ 2 + 2 * B) * (3 * S ^ 3 * (S ^ 2 + B ^ 2 * S + 2 * B))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero S0 n2) (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 3 S0)) n2)]
    linear_combination (-B * S * (S ^ 2 + B ^ 2 * S + 2 * B)) * hy
  refine ⟨n1, n2, ?_⟩
  have num : -3 * S ^ 3 + S * (B * S + 1) * (S ^ 2 + B ^ 2 * S + 2 * B) + (S - B ^ 2) * (S ^ 2 + B ^ 2 * S + 2 * B) -
      (B * S ^ 3 + 3 * S ^ 2 + 2 * B) * (S - B ^ 2) = 6 * B ^ 2 * S ^ 2 := by
    linear_combination (2 * (S + 1) * (S ^ 2 - S + 1)) * hB + f
  rw [mul_assoc m, e2, mul_assoc m, e4, ← f]
  generalize S ^ 2 + B ^ 2 * S + 2 * B = G at *
  generalize S - B ^ 2 = H at *
  field_simp
  linear_combination m * num

/-- The three slopes in the rules with `c = 9 a d/b`, for `S³ = 1 + M`. -/
theorem cube_root_slopes_sum_nine {S y m : ℂ} (hy : 3 * S ^ 2 * y = 2 * (S ^ 3 - 1)) (S0 : S ≠ 0) (h8 : S ^ 3 + 8 ≠ 0) (h1 : S ^ 3 - 1 ≠ 0) :
    S + 2 ≠ 0 ∧ S ^ 2 - 2 * S + 4 ≠ 0 ∧
    m * (3 * (S ^ 3 + 8)⁻¹) + m * (3 * (2 * (S - 1) * y - (S - 1) ^ 2) * ((S - 1) * (S + 2) ^ 3)⁻¹) -
      m * (3 * (-y - (1 - S)) * ((S - 1) * (S ^ 2 - 2 * S + 4))⁻¹) = 12 * (m * (S * (S ^ 3 + 8))⁻¹) := by
  have f : (S + 2) * (S ^ 2 - 2 * S + 4) = S ^ 3 + 8 := by ring
  have g : (S - 1) * (S ^ 2 + S + 1) = S ^ 3 - 1 := by ring
  have f0 := h8
  rw [← f] at f0
  rw [← g] at h1
  have n1 := left_ne_zero_of_mul f0
  have n2 := right_ne_zero_of_mul f0
  have n3 := left_ne_zero_of_mul h1
  have e2 : 3 * (2 * (S - 1) * y - (S - 1) ^ 2) * ((S - 1) * (S + 2) ^ 3)⁻¹ = (S - 1) * (S ^ 2 * (S + 2))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero n3 (pow_ne_zero 3 n1)) (mul_ne_zero (pow_ne_zero 2 S0) n1)]
    linear_combination (2 * (S - 1) * (S + 2)) * hy
  have e3 : 3 * (-y - (1 - S)) * ((S - 1) * (S ^ 2 - 2 * S + 4))⁻¹ = (S ^ 2 - 2 * S - 2) * (S ^ 2 * (S ^ 2 - 2 * S + 4))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero n3 n2) (mul_ne_zero (pow_ne_zero 2 S0) n2)]
    linear_combination (-(S ^ 2 - 2 * S + 4)) * hy
  refine ⟨n1, n2, ?_⟩
  rw [e2, e3, ← f]
  have num : 3 * S ^ 2 + (S - 1) * (S ^ 2 - 2 * S + 4) - (S ^ 2 - 2 * S - 2) * (S + 2) = 12 * S := by ring
  generalize S ^ 2 - 2 * S + 4 = G at *
  generalize S ^ 2 - 2 * S - 2 = K at *
  generalize S + 2 = H at *
  field_simp
  linear_combination m * num

/-- The cube root `W` of `a + b x²` for `b = m a`, over the cube root `A` of `a`. -/
theorem complex_cube_root_of_quadratic {a b m v : ℂ} (hb : b = m * a) (ha : a ∈ Complex.slitPlane) (hv : a + b * v ^ 2 ∈ Complex.slitPlane) :
    a ^ (3⁻¹ : ℂ) ≠ 0 ∧ (a + b * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 ∧
    ((a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 3 = (a ^ (3⁻¹ : ℂ)) ^ 3 * (1 + m * v ^ 2) ∧
      ∃ W', HasDerivAt (fun v => (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) W' v ∧ 3 * ((a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * W' = 2 * (a ^ (3⁻¹ : ℂ)) ^ 3 * m * v := by
  have h0 := Complex.slitPlane_ne_zero hv
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 2) (b * (2 * v)) v := by
    simpa using (((hasDerivAt_id' v).fun_pow 2).const_mul b).const_add a
  obtain ⟨w3, w0, dW⟩ := complex_third_power_and_derivative hU hv
  obtain ⟨a3, a0, -⟩ := complex_third_power_and_derivative (hasDerivAt_const v a) ha
  dsimp only at w3 w0 dW a3 a0
  refine ⟨a0, w0, by rw [w3, a3, hb]; ring, _, dW, ?_⟩
  rw [a3]
  generalize (a + b * v ^ 2) ^ (3⁻¹ : ℂ) = w at *
  rw [← w3]
  field_simp
  rw [hb]; ring

/-- **The antiderivative of the rules with `c = -3 a d/b`**, for `δ = -1` and `m = k²` or `δ = 1` and `m = -k²`. -/
theorem hasDerivAt_cube_root_quadratic_minus_three {F G W : ℂ → ℂ} {δ A B c d k r W' t : ℂ}
    (hF : ∀ u, 1 + δ * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + δ * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -δ * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -δ * u ^ 2)⁻¹ u)
    (hδ : δ ^ 2 = 1) (hW : HasDerivAt W W' t) (hW' : 3 * W t ^ 2 * W' = 2 * A ^ 3 * (-δ * k ^ 2) * t)
    (hW3 : W t ^ 3 = A ^ 3 * (1 + -δ * k ^ 2 * t ^ 2)) (A0 : A ≠ 0) (k0 : k ≠ 0) (t0 : t ≠ 0) (W0 : W t ≠ 0)
    (hB : B ^ 3 = 2) (hr : r ^ 2 = 3) (hc : -δ * k ^ 2 * c = -3 * d) (d0 : d ≠ 0) (J0 : c + d * t ^ 2 ≠ 0) (D0 : A + B * W t ≠ 0)
    (h1 : 1 + δ * (r * (k * t)⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : 1 + δ * (r * (A - B * W t) * (A * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + -δ * (k * t) ^ 2 ∈ Complex.slitPlane) (h4 : 1 + -δ * (A * k * t * (A + B * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => k * F (r * (k * v)⁻¹) * (2 * B ^ 2 * r * A * d)⁻¹ + k * F (r * (A - B * W v) * (A * k * v)⁻¹) * (2 * B ^ 2 * r * A * d)⁻¹ +
      -δ * k * G (k * v) * (6 * B ^ 2 * A * d)⁻¹ - -δ * k * G (A * k * v * (A + B * W v)⁻¹) * (2 * B ^ 2 * A * d)⁻¹) (W t * (c + d * t ^ 2))⁻¹ t := by
  have dk := (hasDerivAt_id' t).const_mul k
  have dAk := (hasDerivAt_id' t).const_mul (A * k)
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have B0 : B ≠ 0 := fun h => by norm_num [h] at hB
  have δ0 : δ ≠ 0 := fun h => by norm_num [h] at hδ
  have d1 := hasDerivAt_quotient_of_mem_slitPlane hF (hasDerivAt_const t r) dk (mul_ne_zero k0 t0) h1
  have d2 := hasDerivAt_quotient_of_mem_slitPlane hF (((hW.const_mul B).const_sub A).const_mul r) dAk (mul_ne_zero (mul_ne_zero A0 k0) t0) h2
  have d3 := (hG _ h3).comp t dk
  have d4 := hasDerivAt_quotient_of_mem_slitPlane hG dAk ((hW.const_mul B).const_add A) D0 h4
  refine (((((d1.const_mul k).mul_const _).fun_add ((d2.const_mul k).mul_const _)).fun_add ((d3.const_mul (-δ * k)).mul_const _)).fun_sub
    ((d4.const_mul (-δ * k)).mul_const _)).congr_deriv ?_
  clear d1 d2 d3 d4 h1 h2 h3 h4 hF hG hW dk dAk
  obtain ⟨S, hS⟩ : ∃ S, W t = A * S := ⟨A⁻¹ * W t, by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, W' * t = A * y := ⟨A⁻¹ * (W' * t), by field_simp⟩
  rw [hS] at hW' hW3 W0 D0 ⊢
  have S0 := right_ne_zero_of_mul W0
  obtain ⟨m, hm⟩ : ∃ m, m = -δ * k ^ 2 := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero (neg_ne_zero.2 δ0) (pow_ne_zero 2 k0)
  rw [← hm] at hW3 hW' hc
  have A3 := pow_ne_zero 3 A0
  have S3 : S ^ 3 = 1 + m * t ^ 2 := mul_left_cancel₀ A3 (by linear_combination hW3)
  have y3 : 3 * S ^ 2 * y = 2 * (S ^ 3 - 1) := mul_left_cancel₀ A3 (by linear_combination t * hW' - 3 * A ^ 2 * S ^ 2 * hy - 2 * A ^ 3 * S3)
  have J : c + d * t ^ 2 = d * m⁻¹ * (S ^ 3 - 4) := by field_simp; linear_combination hc - d * S3
  have S4 : S ^ 3 - 4 ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  obtain ⟨n1, n2, e⟩ := cube_root_slopes_sum_minus_three (m := m) hB y3 S0 S4
  have kt : k ^ 2 * t ^ 2 = -δ * (S ^ 3 - 1) := by linear_combination δ * S3 + δ * t ^ 2 * hm - k ^ 2 * t ^ 2 * hδ
  have q1 : (k * t) ^ 2 + δ * r ^ 2 = -δ * (S ^ 3 - 4) := by linear_combination kt + δ * hr
  have q2 : (A * k * t) ^ 2 + δ * (r * (A - B * (A * S))) ^ 2 = -δ * A ^ 2 * (S - B ^ 2) ^ 3 := by
    linear_combination A ^ 2 * kt + δ * A ^ 2 * (1 - B * S) ^ 2 * hr - δ * A ^ 2 * (B ^ 3 + 2 - 3 * B * S) * hB
  have q3 : 1 + -δ * (k * t) ^ 2 = S ^ 3 := by linear_combination -S3 - t ^ 2 * hm
  have q4 : (A + B * (A * S)) ^ 2 + -δ * (A * k * t) ^ 2 = A ^ 2 * (S * (S ^ 2 + B ^ 2 * S + 2 * B)) := by linear_combination A ^ 2 * q3
  have cancel {e c X Z Y : ℂ} (c0 : c ≠ 0) (h : e * X = c * Z) : e * (X * (c * Y)⁻¹) = Z * Y⁻¹ := by
    rw [← mul_assoc, h, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ c0, one_mul]
  have km : k ^ 2 = -δ * m := by linear_combination δ * hm - k ^ 2 * hδ
  have t1 : k * ((0 * (k * t) - r * (k * 1)) * (-δ * (S ^ 3 - 4))⁻¹) = r * -m * (S ^ 3 - 4)⁻¹ :=
    cancel (neg_ne_zero.2 δ0) (by linear_combination -r * km)
  have t2 : k * ((r * -(B * W') * (A * k * t) - r * (A - B * (A * S)) * (A * k * 1)) * (-δ * A ^ 2 * (S - B ^ 2) ^ 3)⁻¹) =
      r * (m * (-(B * y) - (1 - B * S))) * ((S - B ^ 2) ^ 3)⁻¹ :=
    cancel (mul_ne_zero (neg_ne_zero.2 δ0) (pow_ne_zero 2 A0))
      (by linear_combination -r * B * A * k ^ 2 * hy + r * A ^ 2 * (-(B * y) - (1 - B * S)) * km)
  have t3 : -δ * k * ((S ^ 3)⁻¹ * (k * 1)) = m * (S ^ 3)⁻¹ := by linear_combination -(S ^ 3)⁻¹ * hm
  have t4 : -δ * k * ((A * k * 1 * (A + B * (A * S)) - A * k * t * (B * W')) * (A ^ 2 * (S * (S ^ 2 + B ^ 2 * S + 2 * B)))⁻¹) =
      m * ((1 + B * S) - B * y) * (S * (S ^ 2 + B ^ 2 * S + 2 * B))⁻¹ :=
    cancel (pow_ne_zero 2 A0) (by linear_combination δ * k ^ 2 * A * B * hy - A ^ 2 * ((1 + B * S) - B * y) * hm)
  rw [q1, q2, q3, q4, J, t1, t2, t3, t4]
  have c1 : r * (2 * B ^ 2 * r * A * d)⁻¹ = (2 * B ^ 2 * A * d)⁻¹ := by field_simp
  have c2 : (6 * B ^ 2 * A * d)⁻¹ = 3⁻¹ * (2 * B ^ 2 * A * d)⁻¹ := by field_simp; norm_num
  have c3 : (A * S * (d * m⁻¹ * (S ^ 3 - 4)))⁻¹ = (2 * B ^ 2 * A * d)⁻¹ * (2 * B ^ 2 * (m * (S * (S ^ 3 - 4))⁻¹)) := by field_simp
  rw [c2, c3, ← e]
  linear_combination (-m * (S ^ 3 - 4)⁻¹ + m * (-(B * y) - (1 - B * S)) * ((S - B ^ 2) ^ 3)⁻¹) * c1

/-- **The antiderivative of the rules with `c = 9 a d/b`**, for `ε = 1` and `m = k²` or `ε = -1` and `m = -k²`. -/
theorem hasDerivAt_cube_root_quadratic_nine {F G W : ℂ → ℂ} {ε A c d k r W' t : ℂ}
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -ε * u ^ 2)⁻¹ u)
    (hε : ε ^ 2 = 1) (hW : HasDerivAt W W' t) (hW' : 3 * W t ^ 2 * W' = 2 * A ^ 3 * (ε * k ^ 2) * t)
    (hW3 : W t ^ 3 = A ^ 3 * (1 + ε * k ^ 2 * t ^ 2)) (A0 : A ≠ 0) (k0 : k ≠ 0) (t0 : t ≠ 0) (W0 : W t ≠ 0)
    (hr : r ^ 2 = 3) (hc : ε * k ^ 2 * c = 9 * d) (d0 : d ≠ 0) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + ε * (k * t * 3⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : 1 + ε * ((A - W t) ^ 2 * (3 * A ^ 2 * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + -ε * (r * (A - W t) * (A * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => ε * k * F (k * v * 3⁻¹) * (12 * A * d)⁻¹ + k * F ((A - W v) ^ 2 * (3 * A ^ 2 * k * v)⁻¹) * (12 * A * d)⁻¹ -
      k * G (r * (A - W v) * (A * k * v)⁻¹) * (4 * r * A * d)⁻¹) (W t * (c + d * t ^ 2))⁻¹ t := by
  have dk := (hasDerivAt_id' t).const_mul k
  have dAk := (hasDerivAt_id' t).const_mul (A * k)
  have dBk := (hasDerivAt_id' t).const_mul (3 * A ^ 2 * k)
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have d1 := hasDerivAt_quotient_of_mem_slitPlane hF dk (hasDerivAt_const t (3 : ℂ)) three_ne_zero h1
  have d2 := hasDerivAt_quotient_of_mem_slitPlane hF ((hW.const_sub A).fun_pow 2) dBk
    (mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 A0)) k0) t0) h2
  have d3 := hasDerivAt_quotient_of_mem_slitPlane hG ((hW.const_sub A).const_mul r) dAk (mul_ne_zero (mul_ne_zero A0 k0) t0) h3
  refine ((((d1.const_mul (ε * k)).mul_const _).fun_add ((d2.const_mul k).mul_const _)).fun_sub ((d3.const_mul k).mul_const _)).congr_deriv ?_
  clear d1 d2 d3 h1 h2 h3 hF hG hW dk dAk dBk
  obtain ⟨S, hS⟩ : ∃ S, W t = A * S := ⟨A⁻¹ * W t, by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, W' * t = A * y := ⟨A⁻¹ * (W' * t), by field_simp⟩
  rw [hS] at hW' hW3 W0 ⊢
  have S0 := right_ne_zero_of_mul W0
  obtain ⟨m, hm⟩ : ∃ m, m = ε * k ^ 2 := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero ε0 (pow_ne_zero 2 k0)
  rw [← hm] at hW3 hW' hc
  have A3 := pow_ne_zero 3 A0
  have S3 : S ^ 3 = 1 + m * t ^ 2 := mul_left_cancel₀ A3 (by linear_combination hW3)
  have y3 : 3 * S ^ 2 * y = 2 * (S ^ 3 - 1) := mul_left_cancel₀ A3 (by linear_combination t * hW' - 3 * A ^ 2 * S ^ 2 * hy - 2 * A ^ 3 * S3)
  have J : c + d * t ^ 2 = d * m⁻¹ * (S ^ 3 + 8) := by field_simp; linear_combination hc - d * S3
  have S8 : S ^ 3 + 8 ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  have S1 : S ^ 3 - 1 ≠ 0 := by rw [S3, add_sub_cancel_left]; exact mul_ne_zero m0 (pow_ne_zero 2 t0)
  obtain ⟨n1, n2, e⟩ := cube_root_slopes_sum_nine (m := m) y3 S0 S8 S1
  have kt : k ^ 2 * t ^ 2 = ε * (S ^ 3 - 1) := by linear_combination -ε * S3 - ε * t ^ 2 * hm - k ^ 2 * t ^ 2 * hε
  have q1 : 3 ^ 2 + ε * (k * t) ^ 2 = 1 * (S ^ 3 + 8) := by linear_combination -S3 - t ^ 2 * hm
  have q2 : (3 * A ^ 2 * k * t) ^ 2 + ε * ((A - A * S) ^ 2) ^ 2 = ε * A ^ 4 * ((S - 1) * (S + 2) ^ 3) := by
    linear_combination 9 * A ^ 4 * kt
  have q3 : (A * k * t) ^ 2 + -ε * (r * (A - A * S)) ^ 2 = ε * A ^ 2 * ((S - 1) * (S ^ 2 - 2 * S + 4)) := by
    linear_combination A ^ 2 * kt - ε * A ^ 2 * (1 - S) ^ 2 * hr
  have cancel {e c X Z Y : ℂ} (c0 : c ≠ 0) (h : e * X = c * Z) : e * (X * (c * Y)⁻¹) = Z * Y⁻¹ := by
    rw [← mul_assoc, h, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ c0, one_mul]
  have km : k ^ 2 = ε * m := by linear_combination -ε * hm - k ^ 2 * hε
  have t1 : ε * k * ((k * 1 * 3 - k * t * 0) * (1 * (S ^ 3 + 8))⁻¹) = 3 * m * (S ^ 3 + 8)⁻¹ :=
    cancel one_ne_zero (by linear_combination -3 * hm)
  have t2 : k * ((((2 : ℕ) : ℂ) * (A - A * S) ^ (2 - 1) * -W' * (3 * A ^ 2 * k * t) - (A - A * S) ^ 2 * (3 * A ^ 2 * k * 1)) *
      (ε * A ^ 4 * ((S - 1) * (S + 2) ^ 3))⁻¹) = m * (3 * (2 * (S - 1) * y - (S - 1) ^ 2)) * ((S - 1) * (S + 2) ^ 3)⁻¹ :=
    cancel (mul_ne_zero ε0 (pow_ne_zero 4 A0)) (by
      norm_num
      linear_combination 6 * A ^ 3 * (S - 1) * k ^ 2 * hy + 3 * A ^ 4 * (2 * (S - 1) * y - (S - 1) ^ 2) * km)
  have t3 : k * ((r * -W' * (A * k * t) - r * (A - A * S) * (A * k * 1)) * (ε * A ^ 2 * ((S - 1) * (S ^ 2 - 2 * S + 4)))⁻¹) =
      r * (m * (-y - (1 - S))) * ((S - 1) * (S ^ 2 - 2 * S + 4))⁻¹ :=
    cancel (mul_ne_zero ε0 (pow_ne_zero 2 A0)) (by linear_combination -r * A * k ^ 2 * hy + r * A ^ 2 * (-y - (1 - S)) * km)
  rw [q1, q2, q3, J, t1, t2, t3]
  have c1 : r * (4 * r * A * d)⁻¹ = 3 * (12 * A * d)⁻¹ := by field_simp; norm_num
  have c3 : (A * S * (d * m⁻¹ * (S ^ 3 + 8)))⁻¹ = (12 * A * d)⁻¹ * (12 * (m * (S * (S ^ 3 + 8))⁻¹)) := by field_simp
  rw [c3, ← e]
  linear_combination -(m * (-y - (1 - S))) * ((S - 1) * (S ^ 2 - 2 * S + 4))⁻¹ * c1

/-! ### The listed expressions vary -/

/-- The normalized cube root varies. -/
theorem cube_root_of_quadratic_varies {a b m t : ℂ} (hb : b = m * a) (m0 : m ≠ 0) (ha : a ∈ Complex.slitPlane)
    (h : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => (a + b * v ^ 2) ^ (3⁻¹ : ℂ) * (a ^ (3⁻¹ : ℂ))⁻¹) ∧
      ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (a + b * v ^ 2) ^ (3⁻¹ : ℂ) * (a ^ (3⁻¹ : ℂ))⁻¹) v := by
  have H (v : ℂ) (hv : a + b * v ^ 2 ∈ Complex.slitPlane) := (complex_cube_root_of_quadratic hb ha hv).2.2.2
  refine ⟨⟨deriv fun v => (a + b * v ^ 2) ^ (3⁻¹ : ℂ) * (a ^ (3⁻¹ : ℂ))⁻¹, ?_⟩, h.mono fun v hv => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds h, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hv v0
    obtain ⟨W', hW, e⟩ := H v hv
    have a0 := (complex_cube_root_of_quadratic hb ha hv).1
    refine ⟨(hW.mul_const _).differentiableAt.hasDerivAt, ?_⟩
    rw [(hW.mul_const _).deriv]
    refine mul_ne_zero (fun h0 => ?_) (inv_ne_zero a0)
    rw [h0, mul_zero] at e
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 a0)) m0) (by simpa using v0) e.symm
  · obtain ⟨W', hW, -⟩ := H v hv
    exact (hW.mul_const _).differentiableAt

/-- The listed expressions of the rules with `c = -3 a d/b` vary, and `A + B W` is not 0 at the other points near `t`. -/
theorem cube_root_quadratic_minus_three_varies {S W : ℂ → ℂ} {δ A B k r t : ℂ} (hS : HasNonzeroDerivativeNear t S)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ S v) (hδ : δ ^ 2 = 1) (A0 : A ≠ 0) (k0 : k ≠ 0) (hB : B ^ 3 = 2) (hr : r ^ 2 = 3)
    (hW : ∀ᶠ v in 𝓝 t, W v = A * S v ∧ S v ^ 3 = 1 + -δ * k ^ 2 * v ^ 2) :
    (∀ᶠ v in 𝓝[≠] t, v ≠ 0 ∧ A + B * W v ≠ 0) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + δ * (r * (k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + δ * (r * (A - B * W v) * (A * k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -δ * (k * v) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -δ * (A * k * v * (A + B * W v)⁻¹) ^ 2) := by
  have B0 : B ≠ 0 := fun h => by norm_num [h] at hB
  have δ0 : δ ≠ 0 := fun h => by norm_num [h] at hδ
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.X ^ 3 - 1) 0 (by simp)
  have P3 := hS.eventually_eval_ne_zero hd (.X - .C (B ^ 2)) 0 (by simp [B0])
  have P4 := hS.eventually_eval_ne_zero hd (.C (B ^ 2) * .X ^ 2 - 1) 0 (by simp)
  have P5 := hS.eventually_eval_ne_zero hd (1 + .C B * .X) 0 (by simp)
  have P6 := hS.eventually_eval_ne_zero hd (.C B * .X ^ 3 + 3 * .X ^ 2 + .C (2 * B)) 0 (by simp [B0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_ofNat] at P1 P2 P3 P4 P5 P6
  have hW' := hW.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  have v0 := eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t
  have cube (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by simpa using (hasDerivAt_id' z).fun_pow 3
  have kv {v : ℂ} (h : S v ^ 3 = 1 + -δ * k ^ 2 * v ^ 2) : k ^ 2 * v ^ 2 = -δ * (S v ^ 3 - 1) := by
    linear_combination δ * h - k ^ 2 * v ^ 2 * hδ
  refine ⟨?_, hS.of_eventually_comp (g := fun z => 1 - 3 * (z ^ 3 - 1)⁻¹) (g' := fun z => 9 * z ^ 2 * ((z ^ 3 - 1) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => (z - B ^ 2) ^ 3 * (z ^ 3 - 1)⁻¹)
      (g' := fun z => 3 * (z - B ^ 2) ^ 2 * (B ^ 2 * z ^ 2 - 1) * ((z ^ 3 - 1) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => z ^ 3) (g' := fun z => 3 * z ^ 2) ?_ ?_,
    hS.of_eventually_comp (g := fun z => 1 + (z ^ 3 - 1) * ((1 + B * z) ^ 2)⁻¹)
      (g' := fun z => (B * z ^ 3 + 3 * z ^ 2 + 2 * B) * ((1 + B * z) ^ 3)⁻¹) ?_ ?_⟩
  · filter_upwards [hW', v0, P5] with v h h0 h5
    refine ⟨by simpa using h0, ?_⟩
    rw [h.1, show A + B * (A * S v) = A * (1 + B * S v) by ring]
    exact mul_ne_zero A0 h5
  · filter_upwards [P1, P2] with v h1 h2
    refine ⟨((((cube _).sub_const 1).fun_inv h2).const_mul 3 |>.const_sub 1).congr_deriv (by field_simp; norm_num), ?_⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)) (inv_ne_zero (pow_ne_zero 2 h2))
  · filter_upwards [hW', v0, P2] with v h h0 h2
    have v0 : v ≠ 0 := by simpa using h0
    have e : δ * (r * (k * v)⁻¹) ^ 2 = -3 * (S v ^ 3 - 1)⁻¹ := by
      rw [mul_pow, inv_pow, mul_pow, kv h.2, hr]
      field_simp
    rw [e]; ring
  · filter_upwards [P1, P2, P3, P4] with v h1 h2 h3 h4
    refine ⟨((((hasDerivAt_id' _).sub_const (B ^ 2)).fun_pow 3).fun_mul (((cube _).sub_const 1).fun_inv h2)).congr_deriv ?_, ?_⟩
    · field_simp
      norm_num
      ring
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) h4) (inv_ne_zero (pow_ne_zero 2 h2))
  · filter_upwards [hW', v0, P2] with v h h0 h2
    have v0 : v ≠ 0 := by simpa using h0
    have e : δ * (r * (A - B * W v) * (A * k * v)⁻¹) ^ 2 = -3 * (1 - B * S v) ^ 2 * (S v ^ 3 - 1)⁻¹ := by
      rw [h.1, show r * (A - B * (A * S v)) * (A * k * v)⁻¹ = r * (1 - B * S v) * (k * v)⁻¹ by field_simp, mul_pow, inv_pow, mul_pow, mul_pow k,
        kv h.2, hr]
      field_simp
    rw [e]
    field_simp
    linear_combination (B ^ 3 + 2 - 3 * B * S v) * hB
  · filter_upwards [P1] with v h1
    exact ⟨cube _, mul_ne_zero three_ne_zero (pow_ne_zero 2 h1)⟩
  · filter_upwards [hW'] with v h
    linear_combination -h.2
  · filter_upwards [P5, P6] with v h5 h6
    refine ⟨((((cube _).sub_const 1).fun_mul ((((hasDerivAt_id' _).const_mul B).const_add 1).fun_pow 2 |>.fun_inv (pow_ne_zero 2 h5))).const_add
      1).congr_deriv ?_, mul_ne_zero h6 (inv_ne_zero (pow_ne_zero 3 h5))⟩
    norm_num
    field_simp
    ring
  · filter_upwards [hW', P5] with v h h5
    have e : -δ * (A * k * v * (A + B * W v)⁻¹) ^ 2 = (S v ^ 3 - 1) * ((1 + B * S v) ^ 2)⁻¹ := by
      rw [h.1, show A * k * v * (A + B * (A * S v))⁻¹ = k * v * (1 + B * S v)⁻¹ by field_simp, mul_pow, inv_pow, mul_pow, kv h.2]
      linear_combination (S v ^ 3 - 1) * ((1 + B * S v) ^ 2)⁻¹ * hδ
    rw [e]

/-- The listed expressions of the rules with `c = 9 a d/b` vary. -/
theorem cube_root_quadratic_nine_varies {S W : ℂ → ℂ} {ε A k r t : ℂ} (hS : HasNonzeroDerivativeNear t S)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ S v) (hε : ε ^ 2 = 1) (A0 : A ≠ 0) (k0 : k ≠ 0) (hr : r ^ 2 = 3)
    (hW : ∀ᶠ v in 𝓝 t, W v = A * S v ∧ S v ^ 3 = 1 + ε * k ^ 2 * v ^ 2) :
    (∀ᶠ v in 𝓝[≠] t, v ≠ 0) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (k * v * 3⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * ((A - W v) ^ 2 * (3 * A ^ 2 * k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (r * (A - W v) * (A * k * v)⁻¹) ^ 2) := by
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.X ^ 3 - 1) 0 (by simp)
  have P3 := hS.eventually_eval_ne_zero hd (.X + 2) 0 (by simp)
  have P4 := hS.eventually_eval_ne_zero hd (.X ^ 2 - 2 * .X - 2) 0 (by simp)
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_ofNat] at P1 P2 P3 P4
  have hW' := hW.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  have v0 : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := (eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t).mono fun v h => by simpa using h
  have cube (z : ℂ) : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by simpa using (hasDerivAt_id' z).fun_pow 3
  have kv {v : ℂ} (h : S v ^ 3 = 1 + ε * k ^ 2 * v ^ 2) : k ^ 2 * v ^ 2 = ε * (S v ^ 3 - 1) := by
    linear_combination -ε * h - k ^ 2 * v ^ 2 * hε
  refine ⟨v0, hS.of_eventually_comp (g := fun z => (z ^ 3 + 8) * 9⁻¹) (g' := fun z => 3 * z ^ 2 * 9⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => 1 + (1 - z) ^ 4 * (9 * (z ^ 3 - 1))⁻¹)
      (g' := fun z => (z + 2) ^ 2 * (z - 1) ^ 4 * (9 * (z ^ 3 - 1) ^ 2)⁻¹) ?_ ?_,
    hS.of_eventually_comp (g := fun z => 1 - 3 * (1 - z) ^ 2 * (z ^ 3 - 1)⁻¹)
      (g' := fun z => 3 * (z ^ 2 - 2 * z - 2) * (z - 1) ^ 2 * ((z ^ 3 - 1) ^ 2)⁻¹) ?_ ?_⟩
  · filter_upwards [P1] with v h1
    exact ⟨((cube _).add_const 8).mul_const _, mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 h1)) (by norm_num)⟩
  · filter_upwards [hW'] with v h
    linear_combination -h.2 * 9⁻¹
  · filter_upwards [P2, P3] with v h2 h3
    have h1 : S v - 1 ≠ 0 := fun h => h2 (by linear_combination (S v ^ 2 + S v + 1) * h)
    refine ⟨((((hasDerivAt_id' _).const_sub 1).fun_pow 4).fun_mul ((((cube _).sub_const 1).const_mul 9).fun_inv
      (mul_ne_zero (by norm_num) h2)) |>.const_add 1).congr_deriv ?_, ?_⟩
    · field_simp
      norm_num
      ring
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 4 h1)) (inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)))
  · filter_upwards [hW', v0, P2] with v h v0 h2
    have e : ε * ((A - W v) ^ 2 * (3 * A ^ 2 * k * v)⁻¹) ^ 2 = (1 - S v) ^ 4 * (9 * (S v ^ 3 - 1))⁻¹ := by
      rw [h.1, show (A - A * S v) ^ 2 * (3 * A ^ 2 * k * v)⁻¹ = (1 - S v) ^ 2 * 3⁻¹ * (k * v)⁻¹ by field_simp, mul_pow, inv_pow, mul_pow k, kv h.2]
      field_simp
      norm_num
    rw [e]
  · filter_upwards [P2, P4] with v h2 h4
    have h1 : S v - 1 ≠ 0 := fun h => h2 (by linear_combination (S v ^ 2 + S v + 1) * h)
    refine ⟨((((hasDerivAt_id' _).const_sub 1).fun_pow 2 |>.const_mul 3).fun_mul (((cube _).sub_const 1).fun_inv h2) |>.const_sub
      1).congr_deriv ?_, ?_⟩
    · field_simp
      norm_num
      ring
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero h4) (pow_ne_zero 2 h1)) (inv_ne_zero (pow_ne_zero 2 h2))
  · filter_upwards [hW', v0, P2] with v h v0 h2
    have e : -ε * (r * (A - W v) * (A * k * v)⁻¹) ^ 2 = -3 * (1 - S v) ^ 2 * (S v ^ 3 - 1)⁻¹ := by
      rw [h.1, show r * (A - A * S v) * (A * k * v)⁻¹ = r * (1 - S v) * (k * v)⁻¹ by field_simp, mul_pow, inv_pow, mul_pow, mul_pow k, kv h.2, hr]
      field_simp
    rw [e]; ring

/-! ### With the printed cube roots -/

/-- `hasDerivAt_cube_root_quadratic_minus_three` with the principal cube roots of `a` and `a + b x²`. -/
theorem hasDerivAt_principal_cube_root_quadratic_minus_three {F G : ℂ → ℂ} {δ a b c d k t : ℂ}
    (hF : ∀ u, 1 + δ * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + δ * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -δ * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -δ * u ^ 2)⁻¹ u)
    (hδ : δ ^ 2 = 1) (hk : -δ * k ^ 2 * a = b) (ha : a ∈ Complex.slitPlane) (b0 : b ≠ 0) (d0 : d ≠ 0) (hc : b * c + 3 * a * d = 0)
    (hu : a + b * t ^ 2 ∈ Complex.slitPlane) (J0 : c + d * t ^ 2 ≠ 0) (t0 : t ≠ 0)
    (D0 : a ^ (3⁻¹ : ℂ) + 2 ^ (3⁻¹ : ℂ) * (a + b * t ^ 2) ^ (3⁻¹ : ℂ) ≠ 0)
    (h1 : 1 + δ * (ComplexFunctions.sqrt 3 * (k * t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + δ * (ComplexFunctions.sqrt 3 * (a ^ (3⁻¹ : ℂ) - 2 ^ (3⁻¹ : ℂ) * (a + b * t ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + -δ * (k * t) ^ 2 ∈ Complex.slitPlane)
    (h4 : 1 + -δ * (a ^ (3⁻¹ : ℂ) * k * t * (a ^ (3⁻¹ : ℂ) + 2 ^ (3⁻¹ : ℂ) * (a + b * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => k * F (ComplexFunctions.sqrt 3 * (k * v)⁻¹) * (2 * 2 ^ (2 * 3⁻¹ : ℂ) * ComplexFunctions.sqrt 3 * a ^ (3⁻¹ : ℂ) * d)⁻¹ +
      k * F (ComplexFunctions.sqrt 3 * (a ^ (3⁻¹ : ℂ) - 2 ^ (3⁻¹ : ℂ) * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * v)⁻¹) *
        (2 * 2 ^ (2 * 3⁻¹ : ℂ) * ComplexFunctions.sqrt 3 * a ^ (3⁻¹ : ℂ) * d)⁻¹ +
      -δ * k * G (k * v) * (6 * 2 ^ (2 * 3⁻¹ : ℂ) * a ^ (3⁻¹ : ℂ) * d)⁻¹ -
      -δ * k * G (a ^ (3⁻¹ : ℂ) * k * v * (a ^ (3⁻¹ : ℂ) + 2 ^ (3⁻¹ : ℂ) * (a + b * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) * (2 * 2 ^ (2 * 3⁻¹ : ℂ) * a ^ (3⁻¹ : ℂ) * d)⁻¹)
      ((a + b * t ^ 2) ^ (3⁻¹ : ℂ) * (c + d * t ^ 2))⁻¹ t := by
  have a0 := Complex.slitPlane_ne_zero ha
  have k0 : k ≠ 0 := fun h => b0 (by rw [← hk, h]; ring)
  obtain ⟨A0, W0, W3, W', dW, e⟩ := complex_cube_root_of_quadratic hk.symm ha hu
  have hB : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := by rw [← Complex.cpow_nat_mul]; norm_num
  rw [cpow_two_thirds]
  exact hasDerivAt_cube_root_quadratic_minus_three hF hG hδ dW e W3 A0 k0 t0 W0 hB complex_sqrt_three_sq
    (mul_left_cancel₀ a0 (by linear_combination hc + c * hk)) d0 J0 D0 h1 h2 h3 h4

/-- `hasDerivAt_cube_root_quadratic_nine` with the principal cube roots of `a` and `a + b x²`. -/
theorem hasDerivAt_principal_cube_root_quadratic_nine {F G : ℂ → ℂ} {ε a b c d k t : ℂ}
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    (hG : ∀ u, 1 + -ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt G (1 + -ε * u ^ 2)⁻¹ u)
    (hε : ε ^ 2 = 1) (hk : ε * k ^ 2 * a = b) (ha : a ∈ Complex.slitPlane) (b0 : b ≠ 0) (d0 : d ≠ 0) (hc : b * c - 9 * a * d = 0)
    (hu : a + b * t ^ 2 ∈ Complex.slitPlane) (J0 : c + d * t ^ 2 ≠ 0) (t0 : t ≠ 0)
    (h1 : 1 + ε * (k * t * 3⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + ε * ((a ^ (3⁻¹ : ℂ) - (a + b * t ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * (3 * (a ^ (3⁻¹ : ℂ)) ^ 2 * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : 1 + -ε * (ComplexFunctions.sqrt 3 * (a ^ (3⁻¹ : ℂ) - (a + b * t ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => ε * k * F (k * v * 3⁻¹) * (12 * a ^ (3⁻¹ : ℂ) * d)⁻¹ +
      k * F ((a ^ (3⁻¹ : ℂ) - (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * (3 * (a ^ (3⁻¹ : ℂ)) ^ 2 * k * v)⁻¹) * (12 * a ^ (3⁻¹ : ℂ) * d)⁻¹ -
      k * G (ComplexFunctions.sqrt 3 * (a ^ (3⁻¹ : ℂ) - (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * v)⁻¹) *
        (4 * ComplexFunctions.sqrt 3 * a ^ (3⁻¹ : ℂ) * d)⁻¹)
      ((a + b * t ^ 2) ^ (3⁻¹ : ℂ) * (c + d * t ^ 2))⁻¹ t := by
  have a0 := Complex.slitPlane_ne_zero ha
  have k0 : k ≠ 0 := fun h => b0 (by rw [← hk, h]; ring)
  obtain ⟨A0, W0, W3, W', dW, e⟩ := complex_cube_root_of_quadratic hk.symm ha hu
  exact hasDerivAt_cube_root_quadratic_nine hF hG hε dW e W3 A0 k0 t0 W0 complex_sqrt_three_sq
    (mul_left_cancel₀ a0 (by linear_combination hc + c * hk)) d0 J0 h1 h2 h3

/-- `cube_root_quadratic_minus_three_varies` with the principal cube roots of `a` and `a + b x²`. -/
theorem principal_cube_root_quadratic_minus_three_varies {δ a b k t : ℂ} (hδ : δ ^ 2 = 1) (hk : -δ * k ^ 2 * a = b)
    (ha : a ∈ Complex.slitPlane) (b0 : b ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    k ≠ 0 ∧ (∀ᶠ v in 𝓝[≠] t, v ≠ 0 ∧ a ^ (3⁻¹ : ℂ) + 2 ^ (3⁻¹ : ℂ) * (a + b * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + δ * (ComplexFunctions.sqrt 3 * (k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + δ * (ComplexFunctions.sqrt 3 *
      (a ^ (3⁻¹ : ℂ) - 2 ^ (3⁻¹ : ℂ) * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -δ * (k * v) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -δ * (a ^ (3⁻¹ : ℂ) * k * v *
      (a ^ (3⁻¹ : ℂ) + 2 ^ (3⁻¹ : ℂ) * (a + b * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2) := by
  have k0 : k ≠ 0 := fun h => b0 (by rw [← hk, h]; ring)
  have m0 : -δ * k ^ 2 ≠ 0 := fun h => b0 (by rw [← hk, h, zero_mul])
  obtain ⟨hS, hd⟩ := cube_root_of_quadratic_varies hk.symm m0 ha hu
  have hB : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := by rw [← Complex.cpow_nat_mul]; norm_num
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero ha))
  refine ⟨k0, cube_root_quadratic_minus_three_varies hS hd hδ A0 k0 hB complex_sqrt_three_sq (hu.mono fun v hv => ⟨by linear_combination -(a + b * v ^ 2) ^ (3⁻¹ : ℂ) * mul_inv_cancel₀ A0, ?_⟩)⟩
  have h := (complex_cube_root_of_quadratic hk.symm ha hv).2.2.1
  rw [mul_pow, h, inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 A0), one_mul]

/-- `cube_root_quadratic_nine_varies` with the principal cube roots of `a` and `a + b x²`. -/
theorem principal_cube_root_quadratic_nine_varies {ε a b k t : ℂ} (hε : ε ^ 2 = 1) (hk : ε * k ^ 2 * a = b)
    (ha : a ∈ Complex.slitPlane) (b0 : b ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    k ≠ 0 ∧ (∀ᶠ v in 𝓝[≠] t, v ≠ 0) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (k * v * 3⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + ε * ((a ^ (3⁻¹ : ℂ) - (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * (3 * (a ^ (3⁻¹ : ℂ)) ^ 2 * k * v)⁻¹) ^ 2) ∧
    HasNonzeroDerivativeNear t (fun v => 1 + -ε * (ComplexFunctions.sqrt 3 *
      (a ^ (3⁻¹ : ℂ) - (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) * (a ^ (3⁻¹ : ℂ) * k * v)⁻¹) ^ 2) := by
  have k0 : k ≠ 0 := fun h => b0 (by rw [← hk, h]; ring)
  have m0 : ε * k ^ 2 ≠ 0 := fun h => b0 (by rw [← hk, h, zero_mul])
  obtain ⟨hS, hd⟩ := cube_root_of_quadratic_varies hk.symm m0 ha hu
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero ha))
  refine ⟨k0, cube_root_quadratic_nine_varies hS hd hε A0 k0 complex_sqrt_three_sq (hu.mono fun v hv => ⟨by linear_combination -(a + b * v ^ 2) ^ (3⁻¹ : ℂ) * mul_inv_cancel₀ A0, ?_⟩)⟩
  have h := (complex_cube_root_of_quadratic hk.symm ha hv).2.2.1
  rw [mul_pow, h, inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 A0), one_mul]

end OSR.Toolkit
