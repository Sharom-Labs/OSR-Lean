module

public import OSR.HeadSemantics
public import OSR.Toolkit.CubeRootConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.CubeRootSubstitution

@[expose] public section

/-! # Differentiating antiderivatives with a cube root of a quotient -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The derivative of `-√3 arctan(1/√3 + 2 y/√3) - 3/2 ln|y - 1|`, the antiderivative in the rules with a cube root of a quotient. -/
theorem hasDerivAt_cube_root_quotient {y : ℝ} (h : y ≠ 1) :
    HasDerivAt (fun y => -1 * √3 * Real.arctan (1 * (√3)⁻¹ + 2 * y * (√3)⁻¹) + -1 * (3 * 2⁻¹ * Real.log (y - 1)))
      (-(3 * 2⁻¹) * (y ^ 2 + 2 * y) * (y ^ 3 - 1)⁻¹) y := by
  have s0 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have y1 : y - 1 ≠ 0 := sub_ne_zero.2 h
  have y2 : y ^ 2 + y + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * y + 1)]
  have y3 : y ^ 3 - 1 ≠ 0 := by rw [show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring]; exact mul_ne_zero y1 y2
  have h1 : HasDerivAt (fun y : ℝ => 1 * (√3)⁻¹ + 2 * y * (√3)⁻¹) (2 * (√3)⁻¹) y :=
    ((((hasDerivAt_id' y).const_mul 2).mul_const (√3)⁻¹).const_add (1 * (√3)⁻¹)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id' y).sub_const 1
  refine ((h1.arctan.const_mul (-1 * √3)).add (((h2.log y1).const_mul (3 * 2⁻¹)).const_mul (-1))).congr_deriv ?_
  have e : 1 + (1 * (√(3 : ℝ))⁻¹ + 2 * y * (√3)⁻¹) ^ 2 = 4 * 3⁻¹ * (y ^ 2 + y + 1) := by
    rw [show (1 * (√(3 : ℝ))⁻¹ + 2 * y * (√3)⁻¹) ^ 2 = (1 + 2 * y) ^ 2 * (√3 ^ 2)⁻¹ by field_simp, s2]; ring
  rw [e, show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring]
  have y2' : 1 + y + y ^ 2 ≠ 0 := by convert y2 using 1; ring
  field_simp [y1, y2]
  ring_nf
  field_simp [y2']
  ring

/-- The derivative of `-√3 arctan(1/√3 + 2 y/√3) + 3/2 ln|y - 1|`, the antiderivative in the rules with a cube root of a quotient. -/
theorem hasDerivAt_cube_root_quotient_add_log {y : ℝ} (h : y ≠ 1) :
    HasDerivAt (fun y => -1 * √3 * Real.arctan (1 * (√3)⁻¹ + 2 * y * (√3)⁻¹) + 3 * 2⁻¹ * Real.log (y - 1))
      ((3 * 2⁻¹) * (y ^ 2 + 2) * (y ^ 3 - 1)⁻¹) y := by
  have s0 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have y1 : y - 1 ≠ 0 := sub_ne_zero.2 h
  have y2 : y ^ 2 + y + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * y + 1)]
  have y3 : y ^ 3 - 1 ≠ 0 := by rw [show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring]; exact mul_ne_zero y1 y2
  have h1 : HasDerivAt (fun y : ℝ => 1 * (√3)⁻¹ + 2 * y * (√3)⁻¹) (2 * (√3)⁻¹) y :=
    ((((hasDerivAt_id' y).const_mul 2).mul_const (√3)⁻¹).const_add (1 * (√3)⁻¹)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id' y).sub_const 1
  refine ((h1.arctan.const_mul (-1 * √3)).add ((h2.log y1).const_mul (3 * 2⁻¹))).congr_deriv ?_
  have e : 1 + (1 * (√(3 : ℝ))⁻¹ + 2 * y * (√3)⁻¹) ^ 2 = 4 * 3⁻¹ * (y ^ 2 + y + 1) := by
    rw [show (1 * (√(3 : ℝ))⁻¹ + 2 * y * (√3)⁻¹) ^ 2 = (1 + 2 * y) ^ 2 * (√3 ^ 2)⁻¹ by field_simp, s2]; ring
  rw [e, show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring]
  have y2' : 1 + y + y ^ 2 ≠ 0 := by convert y2 using 1; ring
  field_simp [y1, y2]
  ring_nf
  field_simp [y2']
  ring

/-- `y = q u^(1/3)/v^(1/3)` for linear `u`, `v`: its cube and its derivative. -/
theorem cube_root_quotient_pow_three_and_hasDerivAt {b d u v q : ℝ} {U V : ℝ → ℝ} {x : ℝ} (hU : HasDerivAt U b x) (hV : HasDerivAt V d x) (eu : U x = u) (ev : V x = v)
    (u0 : 0 < u) (v0 : 0 < v) :
    (q * U x ^ (1 * 3⁻¹ : ℝ) * (V x ^ (1 * 3⁻¹ : ℝ))⁻¹) ^ 3 = q ^ 3 * (u * v⁻¹) ∧
      HasDerivAt (fun x => q * U x ^ (1 * 3⁻¹ : ℝ) * (V x ^ (1 * 3⁻¹ : ℝ))⁻¹)
        (q * U x ^ (1 * 3⁻¹ : ℝ) * (V x ^ (1 * 3⁻¹ : ℝ))⁻¹ * (3⁻¹ * (b * v - d * u) * (u * v)⁻¹)) x := by
  subst eu ev
  have cube : ∀ w : ℝ, 0 < w → (w ^ (1 * 3⁻¹ : ℝ)) ^ 3 = w := fun w hw => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  have r1 := (Real.rpow_pos_of_pos u0 (1 * 3⁻¹ : ℝ)).ne'
  have r2 := (Real.rpow_pos_of_pos v0 (1 * 3⁻¹ : ℝ)).ne'
  refine ⟨by rw [mul_pow, mul_pow, inv_pow, cube _ u0, cube _ v0, mul_assoc], ?_⟩
  have h1 := hU.rpow_const (p := (1 * 3⁻¹ : ℝ)) (.inl u0.ne')
  have h2 := (hV.rpow_const (p := (1 * 3⁻¹ : ℝ)) (.inl v0.ne')).inv r2
  refine ((h1.const_mul q).mul h2).congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [Real.rpow_sub_one u0.ne', Real.rpow_sub_one v0.ne']
  have u1 := u0.ne'
  have v1 := v0.ne'
  generalize U x ^ (1 * 3⁻¹ : ℝ) = A at *
  generalize V x ^ (1 * 3⁻¹ : ℝ) = B at *
  field_simp
  ring

/-- Over ℝ a power with exponent 1/3 or 2/3 has a value for a positive base only. -/
theorem real_with_heads_pow_defined_thirds (E : HeadInterpretation ℝ) (u : ℝ) :
    ((PowerExtension.realWithHeads E).powDefined u (1 * 3⁻¹) ↔ 0 < u) ∧
      ((PowerExtension.realWithHeads E).powDefined u (2 * 3⁻¹) ↔ 0 < u) ∧
      ((PowerExtension.realWithHeads E).powDefined u 3⁻¹ ↔ 0 < u) := by
  have h (e : ℝ) (he : e = 1 * 3⁻¹ ∨ e = 2 * 3⁻¹) :
      (PowerExtension.realWithHeads E).powDefined u e ↔ 0 < u := by
    refine ⟨fun hd => ?_, Or.inl⟩
    rcases hd with hp | ⟨_, hi⟩
    · exact hp
    · exact right_of_thirds_int_or (Q := fun _ => True) he (Or.inl (hi.imp fun _ h => ⟨h, trivial⟩))
  exact ⟨h _ (.inl rfl), h _ (.inr rfl), h _ (.inl (one_mul _).symm)⟩

/-- `u^(1/3)` is a cube root, `u^(2/3)` is its square. -/
theorem rpow_thirds {u : ℝ} (hu : 0 < u) : (u ^ (1 * 3⁻¹ : ℝ)) ^ 3 = u ∧ u ^ (2 * 3⁻¹ : ℝ) = (u ^ (1 * 3⁻¹ : ℝ)) ^ 2 ∧
    (u ^ (3⁻¹ : ℝ)) ^ 3 = u ∧ 0 < u ^ (1 * 3⁻¹ : ℝ) ∧ 0 < u ^ (3⁻¹ : ℝ) := by
  refine ⟨?_, ?_, ?_, Real.rpow_pos_of_pos hu _, Real.rpow_pos_of_pos hu _⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  · rw [← Real.rpow_natCast (u ^ (1 * 3⁻¹ : ℝ)), ← Real.rpow_mul hu.le]; congr 1; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num

/-! ### Cube roots of quotients: the values -/

/-- The derivative of the result of 1.1.1.2 #38, with `r = (a + b x)^(1/3)` and `t = (c + d x)^(1/3)`. -/
theorem cube_root_quotient_value {q b d r t : ℝ} (hq : q ^ 3 * b = d) (d0 : d ≠ 0) (r0 : r ≠ 0) (t0 : t ≠ 0) (h : (q * r * t⁻¹) ^ 3 ≠ 1) :
    q * d⁻¹ * (-(3 * 2⁻¹) * ((q * r * t⁻¹) ^ 2 + 2 * (q * r * t⁻¹)) * ((q * r * t⁻¹) ^ 3 - 1)⁻¹ *
      (q * r * t⁻¹ * (3⁻¹ * (b * t ^ 3 - d * r ^ 3) * (r ^ 3 * t ^ 3)⁻¹))) + -1 * q * (2 * d)⁻¹ * (d * (t ^ 3)⁻¹) = 1 * (r * t ^ 2)⁻¹ := by
  subst hq
  have q0 : q ≠ 0 := by rintro rfl; simp at d0
  have b0 := right_ne_zero_of_mul d0
  have e : (q * r * t⁻¹) ^ 3 - 1 = (q ^ 3 * r ^ 3 - t ^ 3) / t ^ 3 := by field_simp
  have h1 : q ^ 3 * r ^ 3 - t ^ 3 ≠ 0 := fun z => h (by rw [z, zero_div] at e; linear_combination e)
  rw [e]
  field_simp
  ring

/-- The derivative of the result of 1.1.1.3 #70, with `δ = d e - c f`, `ε = b e - a f`, and `w = e + f x`. -/
theorem cube_root_quotient_linear_value {q b d f r t w δ ε ρ : ℝ} (hq : q ^ 3 * ε = δ) (δ0 : δ ≠ 0) (r0 : r ≠ 0) (t0 : t ≠ 0) (w0 : w ≠ 0) (ρ0 : ρ ≠ 0)
    (h1 : δ * r ^ 3 - ε * t ^ 3 = ρ * w) (h2 : d * r ^ 3 - b * t ^ 3 = ρ) (h3 : δ * b - ε * d = ρ * f) :
    q * δ⁻¹ * (-(3 * 2⁻¹) * ((q * r * t⁻¹) ^ 2 + 2 * (q * r * t⁻¹)) * ((q * r * t⁻¹) ^ 3 - 1)⁻¹ *
      (q * r * t⁻¹ * (3⁻¹ * (b * t ^ 3 - d * r ^ 3) * (r ^ 3 * t ^ 3)⁻¹))) + q * (2 * δ)⁻¹ * (f * w⁻¹) + -1 * q * (2 * δ)⁻¹ * (d * (t ^ 3)⁻¹) =
      1 * (r * t ^ 2 * w)⁻¹ := by
  subst hq
  have q0 : q ≠ 0 := by rintro rfl; simp at δ0
  have ε0 := right_ne_zero_of_mul δ0
  have e : (q * r * t⁻¹) ^ 3 - 1 = (q ^ 3 * r ^ 3 - t ^ 3) / t ^ 3 := by field_simp
  have ew : w = (q ^ 3 * ε * r ^ 3 - ε * t ^ 3) / ρ := by rw [eq_div_iff ρ0]; linear_combination -h1
  have ef : f = (q ^ 3 * ε * b - ε * d) / ρ := by rw [eq_div_iff ρ0]; linear_combination -h3
  have n1 : q ^ 3 * r ^ 3 - t ^ 3 ≠ 0 := fun z => w0 (by rw [ew, show q ^ 3 * ε * r ^ 3 - ε * t ^ 3 = ε * (q ^ 3 * r ^ 3 - t ^ 3) by ring, z]; simp)
  rw [e, ew, ef, show q ^ 3 * ε * r ^ 3 - ε * t ^ 3 = ε * (q ^ 3 * r ^ 3 - t ^ 3) by ring]
  subst h2
  have hρ : r ^ 3 * d - t ^ 3 * b ≠ 0 := by convert ρ0 using 1; ring
  field_simp
  ring_nf

/-- Derivative of the second quotient, with the square of the numerator root. -/
theorem cube_root_squared_quotient_hasDerivAt {V W : ℝ → ℝ} {x d f q : ℝ}
    (hV : HasDerivAt V d x) (hW : HasDerivAt W f x) (hv : 0 < V x) (hw : 0 < W x) :
    HasDerivAt (fun v => q * V v ^ (2 * 3⁻¹ : ℝ) * (W v ^ (1 * 3⁻¹ : ℝ))⁻¹)
      (q * V x ^ (2 * 3⁻¹ : ℝ) * (W x ^ (1 * 3⁻¹ : ℝ))⁻¹ *
        (3⁻¹ * (2 * d * W x - f * V x) * (V x * W x)⁻¹)) x := by
  have hV' := hV.rpow_const (p := (2 * 3⁻¹ : ℝ)) (.inl hv.ne')
  have r0 : W x ^ (1 * 3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  have hW' := (hW.rpow_const (p := (1 * 3⁻¹ : ℝ)) (.inl hw.ne')).inv r0
  refine ((hV'.const_mul q).mul hW').congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [Real.rpow_sub_one hv.ne', Real.rpow_sub_one hw.ne']
  have v0 := hv.ne'
  have w0 := hw.ne'
  generalize V x ^ (2 * 3⁻¹ : ℝ) = A at *
  generalize W x ^ (1 * 3⁻¹ : ℝ) = B at *
  field_simp
  ring

/-- For the squared-root quotient, the condition on the three slopes cancels the apparent pole at `y = 1`. -/
theorem cube_root_squared_quotient_value {b d f u v w q ρ y : ℝ}
    (b0 : b ≠ 0) (d0 : d ≠ 0) (q0 : q ≠ 0) (ρ0 : ρ ≠ 0)
    (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (hρ : ρ = b * v - d * u) (h : 2 * b * d * w - b * f * v - d * f * u = 0)
    (hq : q ^ 3 * ρ ^ 2 = b * (b * w - f * u)) (hy : y ^ 3 * w = q ^ 3 * v ^ 2) :
    y ^ 3 ≠ 1 ∧
      (2 * q * ρ)⁻¹ * (-b * u⁻¹ + (3 * 2⁻¹) * (y ^ 2 + 2) * (y ^ 3 - 1)⁻¹ *
        (y * (3⁻¹ * (2 * d * w - f * v) * (v * w)⁻¹)) + 2⁻¹ * (f * w⁻¹)) = y / (q * u * v) := by
  have hf : 2 * d * q ^ 3 * ρ = b * f := by
    apply (mul_left_cancel₀ ρ0)
    linear_combination 2 * d * hq + b * h - b * f * hρ
  have hfw : q ^ 3 * ρ * v - b * w = -(f * u) / 2 := by
    apply (mul_left_cancel₀ (mul_ne_zero two_ne_zero d0))
    linear_combination v * hf - h
  have hw : q ^ 3 * v ^ 2 - w = q ^ 3 * d ^ 2 * u ^ 2 / b ^ 2 := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 b0))
    simp only [mul_div_cancel₀ _ (pow_ne_zero 2 b0)]
    linear_combination b * hfw + u / 2 * hf - q ^ 3 * (b * v + d * u) * hρ
  have hy' : (y ^ 3 - 1) * w = q ^ 3 * d ^ 2 * u ^ 2 / b ^ 2 := by linear_combination hy + hw
  have yn : y ^ 3 - 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hy'
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ d0)) (pow_ne_zero _ u0)) (pow_ne_zero _ b0)) hy'.symm
  have hr : (y ^ 3 - 1)⁻¹ * ((2 * d * w - f * v) * (v * w)⁻¹) = 2 * ρ / (u * v) := by
    field_simp
    linear_combination (norm := skip) u / b * h - d * u ^ 2 / b ^ 2 * hf - 2 * ρ * hy'
    field_simp
    ring
  refine ⟨sub_ne_zero.mp yn, ?_⟩
  have cancel : -b * u⁻¹ + ρ * y ^ 3 / (u * v) + 2⁻¹ * (f * w⁻¹) = 0 := by
    field_simp
    linear_combination 2 * ρ * hy + 2 * v * hfw
  rw [show (3 * 2⁻¹) * (y ^ 2 + 2) * (y ^ 3 - 1)⁻¹ * (y * (3⁻¹ * (2 * d * w - f * v) * (v * w)⁻¹)) =
      2⁻¹ * (y ^ 2 + 2) * y * ((y ^ 3 - 1)⁻¹ * ((2 * d * w - f * v) * (v * w)⁻¹)) by ring, hr]
  field_simp at cancel ⊢
  linear_combination cancel

end OSR.Toolkit
