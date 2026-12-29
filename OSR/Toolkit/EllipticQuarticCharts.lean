module

public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticPi
public import OSR.Toolkit.EllipticReal

@[expose] public section

/-!
# The real Legendre chart for a doubled arctangent

For a positive quartic radicand the endpoint kernel is positive. If the parameter
is at least one, that does not suffice: the path must remain on the central side
of the first zero of the Legendre kernel. The written elliptic head tests the path.
-/

namespace OSR.Toolkit

open Filter Set Topology Heads

private theorem abs_two_arctan_lt_half_pi_iff (y : ℝ) :
    |2 * Real.arctan y| < Real.pi / 2 ↔ |y| < 1 := by
  rw [abs_lt, abs_lt]
  constructor <;> rintro ⟨hlo, hhi⟩
  · have hlo' : Real.arctan (-1) < Real.arctan y := by
      rw [Real.arctan_neg, Real.arctan_one]
      linarith
    have hhi' : Real.arctan y < Real.arctan 1 := by rw [Real.arctan_one]; linarith
    exact ⟨Real.arctan_strictMono.lt_iff_lt.1 hlo', Real.arctan_strictMono.lt_iff_lt.1 hhi'⟩
  · have hlo' := Real.arctan_strictMono hlo
    have hhi' := Real.arctan_strictMono hhi
    rw [Real.arctan_neg, Real.arctan_one] at hlo'
    rw [Real.arctan_one] at hhi'
    constructor <;> linarith

private theorem real_elliptic_domain_abs_lt_of_ge_one {φ m : ℝ} (hm : 1 ≤ m)
    (h : RealEllipticDomain φ m) : |φ| < Real.pi / 2 := by
  by_contra! hφ
  have hπ : 0 < Real.pi / 2 := by positivity
  have hφ0 := hπ.trans_le hφ
  have hs : (Real.pi / 2 / |φ|) * |φ| = Real.pi / 2 := div_mul_cancel₀ _ hφ0.ne'
  have hz : Real.pi / 2 / |φ| ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hφ0).2 hφ⟩
  have hk := h _ hz
  rcases abs_choice φ with hpos | hneg
  · rw [hpos] at hs hk
    rw [hs, Real.sin_pi_div_two, one_pow] at hk
    linarith
  · rw [hneg, mul_neg, neg_eq_iff_eq_neg] at hs
    rw [hneg, hs, Real.sin_neg, Real.sin_pi_div_two] at hk
    nlinarith

/-- The F chart for the written amplitude. In the second alternative the path lies before `π/2`
and the endpoint test ensures that it also lies before the first Legendre zero. -/
theorem real_elliptic_domain_two_arctan_iff (y m : ℝ) :
    RealEllipticDomain (2 * Real.arctan y) m ↔
      m < 1 ∨ (|y| < 1 ∧ 0 < 1 - m * Real.sin (2 * Real.arctan y) ^ 2) := by
  constructor
  · intro h
    rcases lt_or_ge m 1 with hm | hm
    · exact .inl hm
    · exact .inr ⟨(abs_two_arctan_lt_half_pi_iff y).1 (real_elliptic_domain_abs_lt_of_ge_one hm h), h.pos⟩
  · rintro (hm | ⟨hy, hk⟩)
    · exact realEllipticDomain_of_lt_one hm _
    · obtain ⟨hlo, hhi⟩ := abs_lt.1 ((abs_two_arctan_lt_half_pi_iff y).2 hy)
      exact realEllipticDomain_of_abs_le hlo.le hhi.le hk

/-- For E the parameter-one boundary is allowed, including at the zero of its continuous kernel. -/
theorem real_elliptic_e_domain_two_arctan_iff (y m : ℝ) :
    RealEllipticEDomain (2 * Real.arctan y) m ↔
      m ≤ 1 ∨ (|y| < 1 ∧ 0 < 1 - m * Real.sin (2 * Real.arctan y) ^ 2) := by
  rw [RealEllipticEDomain, real_elliptic_domain_two_arctan_iff]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · exact .inl h.le
    · exact .inr h
  · intro h
    exact h.imp_right Or.inr

/-- Every doubled-arctangent chart has a real neighborhood of the origin, even when `m > 1`. -/
theorem eventually_real_elliptic_domain_two_arctan_at_zero (q m : ℝ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), RealEllipticDomain (2 * Real.arctan (q * x)) m := by
  have h1 : Continuous fun x : ℝ => |q * x| := by fun_prop
  have h2 : Continuous fun x : ℝ => 1 - m * Real.sin (2 * Real.arctan (q * x)) ^ 2 := by fun_prop
  filter_upwards [h1.continuousAt.eventually_lt_const (show |q * 0| < 1 by simp),
    h2.continuousAt.eventually_const_lt (show 0 < 1 - m * Real.sin (2 * Real.arctan (q * 0)) ^ 2 by simp)]
    with x h1x h2x
  exact (real_elliptic_domain_two_arctan_iff _ _).2 (.inr ⟨h1x, h2x⟩)


/-- The squared sine of the doubled inverse-sine amplitude on the real sine chart. -/
theorem sin_two_arcsin_sq {y : ℝ} (hlo : -1 ≤ y) (hhi : y ≤ 1) :
    Real.sin (2 * Real.arcsin y) ^ 2 = 4 * y ^ 2 * (1 - y ^ 2) := by
  rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_arcsin hlo hhi,
    Real.cos_arcsin, Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 hhi) (show 0 ≤ 1 + y by linarith)])]
  ring

/-- The inverse-sine chart also contains a neighborhood of zero, for any parameter. -/
theorem eventually_real_elliptic_domain_two_arcsin_at_zero (q m : ℝ) :
    ∀ᶠ v in 𝓝 (0 : ℝ), RealEllipticDomain (2 * Real.arcsin (q * v)) m := by
  have h1 : Continuous fun v : ℝ => |2 * Real.arcsin (q * v)| := by fun_prop
  have h2 : Continuous fun v : ℝ => 1 - m * Real.sin (2 * Real.arcsin (q * v)) ^ 2 := by fun_prop
  filter_upwards [h1.continuousAt.eventually_lt_const
      (show |2 * Real.arcsin (q * 0)| < Real.pi / 2 by simp [Real.pi_pos]),
    h2.continuousAt.eventually_const_lt (show 0 < 1 - m * Real.sin (2 * Real.arcsin (q * 0)) ^ 2 by simp)] with v hφ hD
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hφ
  exact realEllipticDomain_of_abs_le hlo.le hhi.le hD

/-- The quartic-to-Legendre identity does not require an inequality on the parameter. -/
theorem quartic_eq_legendre_form {a b c q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hqc : q ^ 4 = c * a⁻¹) (v : ℝ) :
    a + b * v ^ 2 + c * v ^ 4 =
      a * ((1 + (q * v) ^ 2) ^ 2 - 4 * (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) * (q * v) ^ 2) := by
  have hc : c = a * q ^ 4 := by rw [hqc]; field_simp
  rw [hc]
  field_simp
  ring

/-- F differentiation uses the actual amplitude-path domain, not a global selector on `m`. -/
theorem hasDerivAt_ellipticF_two_mul_arctan_on_domain {A : ℝ → ℝ} {a q m t : ℝ}
    (ha : 0 < a) (hp : 0 < A t) (hd : RealEllipticDomain (2 * Real.arctan (q * t)) m)
    (hA : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    HasDerivAt (fun v => realEllipticF (2 * Real.arctan (q * v)) m) (2 * q * √a / √(A t)) t := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  refine (hasDerivAt_realEllipticF_comp (g := fun v => 2 * Real.arctan (q * v)) hd (hasDerivAt_two_mul_arctan q t)
    (one_sub_mul_sin_two_arctan_sq ha hA)).congr_deriv ?_
  rw [sqrt_div_mul_one_add_sq_sq ha hp]
  have := Real.sqrt_pos.2 hp
  have := Real.sqrt_pos.2 ha
  field_simp

/-- The positive-source quartic `1 - 3 x² + x⁴` contains both a central and an outer point,
but only the central point belongs to the written elliptic charts. -/
theorem quartic_central_and_outer_legendre_points :
    (0 < (1 : ℝ) - 3 * 0 ^ 2 + 0 ^ 4 ∧ RealEllipticDomain (2 * Real.arctan 0) (5 / 4)) ∧
      (0 < (1 : ℝ) - 3 * 2 ^ 2 + 2 ^ 4 ∧
        ¬RealEllipticDomain (2 * Real.arctan 2) (5 / 4) ∧
        ¬RealEllipticEDomain (2 * Real.arctan 2) (5 / 4)) := by
  rw [real_elliptic_domain_two_arctan_iff, real_elliptic_domain_two_arctan_iff,
    real_elliptic_e_domain_two_arctan_iff]
  norm_num

/-- The written third-kind head is regular in a neighborhood of amplitude zero for all finite parameters. -/
theorem eventually_real_ellipticPi_domain_two_arctan_at_zero (q n m : ℝ) :
    ∀ᶠ v in 𝓝 (0 : ℝ), RealEllipticPiDomain n (2 * Real.arctan (q * v)) m := by
  have hN : Continuous fun v : ℝ => 1 - n * Real.sin (2 * Real.arctan (q * v)) ^ 2 := by fun_prop
  have hP : Continuous fun v : ℝ => |q * v| := by fun_prop
  filter_upwards [eventually_real_elliptic_domain_two_arctan_at_zero q m,
    hN.continuousAt.eventually_ne (show 1 - n * Real.sin (2 * Real.arctan (q * 0)) ^ 2 ≠ 0 by simp),
    hP.continuousAt.eventually_lt_const (show |q * 0| < 1 by simp)] with v h1 h2 h3
  exact ⟨h1, h2, fun _ => (abs_two_arctan_lt_half_pi_iff _).2 h3⟩

/-- A positive marker for the actual domain of the written third-kind head. -/
def quarticEllipticPiCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1))))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int (-1))) (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .mul (.pow (.var "d") (.int (-1))) (.pow (.int 4) (.int (-1)))))))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.pow (.int 2) (.int (-1))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.app2 .mul (.pow (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int (-1))) (.app2 .mul (.pow (.var "a") (.int (-1))) (.pow (.int 4) (.int (-1))))))))])))

/-- On a positive quartic, this polynomial is positive exactly when the written real arctanh is defined. -/
def quarticArtanhCut : Expr :=
  .app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.pow (.var "x") (.int 2)))

/-- The interior component selected by the written inverse-sine argument. -/
def quarticArcsinCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))

/-- On the interior component, the second written kernel is positive whenever the source is. -/
theorem pos_second_quartic_arcsin_factor {a u v q : ℝ} (ha : 0 < a) (hu : 0 < u) (hq : 0 < q)
    (h : q = a * (u * v)) : 0 < v := by
  rw [h] at hq
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hq ha.le) hu.le

end OSR.Toolkit
