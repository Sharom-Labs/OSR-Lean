module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogParts
import OSR.RubiExtension.Chapter03.Section03_04.ComplexPoleCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RationalIntegerBases
import OSR.RubiExtension.Chapter03.Section03_04.RealRationalIntegerBases

@[expose] public noncomputable section

/-! # Bare children of the affine-power log rule

Polynomial division by the quadratic, in powers of the original affine
factor, closes the residual of integration by parts. Raising a negative
order uses the constant coefficient in that expansion, or its first
nonzero coefficient at a coincident pole. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

section Calculus
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private theorem bare_affine_power {q x : K} (j : ℤ) (hx : x ≠ q ∨ 0 ≤ j)
    (hp : x ≠ q → ∃ F, HasDerivAt F ((x-q)⁻¹) x) :
    ∃ F, HasDerivAt F ((x-q)^j) x := by
  by_cases hj : j = -1
  · subst j
    simpa only [zpow_neg_one] using hp (hx.resolve_right (by decide))
  · have hn : (j : K)+1 ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    have d := affine_integer_primitive (-q) 1 x j
      (hx.imp_left (fun h => by simpa only [one_mul, neg_add_eq_sub] using sub_ne_zero.mpr h))
      (by rwa [one_mul])
    exact ⟨_, d.congr_deriv (by rw [one_mul, neg_add_eq_sub])⟩

omit [CharZero K] in
private theorem quadratic_at_affine_origin (f g q x : K) :
    quadratic f g x = g*(x-q)^2 + 2*g*q*(x-q) + quadratic f g q := by
  unfold quadratic
  ring

private theorem bare_polynomial_over_quadratic {f g q x : K} (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0)
    (d₀ : ∃ F, HasDerivAt F (1/quadratic f g x) x)
    (d₁ : ∃ F, HasDerivAt F ((x-q)/quadratic f g x) x) (j : ℕ) :
    ∃ F, HasDerivAt F ((x-q)^j / quadratic f g x) x := by
  match j with
  | 0 => simpa only [pow_zero] using d₀
  | 1 => simpa only [pow_one] using d₁
  | j+2 =>
    obtain ⟨U,dU⟩ := bare_polynomial_over_quadratic hg hQ d₀ d₁ j
    obtain ⟨V,dV⟩ := bare_polynomial_over_quadratic hg hQ d₀ d₁ (j+1)
    have hn : (j : K)+1 ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    have dW := affine_integer_primitive (-q) 1 x (j : ℤ) (.inr (by omega)) (by push_cast; rwa [one_mul])
    rw [one_mul x, neg_add_eq_sub] at dW
    refine ⟨_, (((dW.sub (dV.const_mul (2*g*q))).sub
      (dU.const_mul (quadratic f g q))).div_const g).congr_deriv ?_⟩
    rw [zpow_natCast]
    field_simp
    rw [quadratic_at_affine_origin f g q x, pow_succ, pow_succ (x-q) j]
    ring
termination_by j
decreasing_by all_goals omega

private def affineOrderScore (j : ℤ) : ℕ :=
  if j < 0 then j.natAbs+1 else j.natAbs

private theorem bare_integer_over_quadratic {f g q x : K} (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0)
    (d₀ : ∃ F, HasDerivAt F (1/quadratic f g x) x)
    (d₁ : ∃ F, HasDerivAt F ((x-q)/quadratic f g x) x)
    (hp : x ≠ q → ∃ F, HasDerivAt F ((x-q)⁻¹) x) (j : ℤ) (hx : x ≠ q ∨ 0 ≤ j) :
    ∃ F, HasDerivAt F ((x-q)^j / quadratic f g x) x := by
  by_cases hj : 0 ≤ j
  · have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    have hpow : (x-q)^j = (x-q)^j.toNat := by
      rw [← zpow_natCast, he]
    rw [hpow]
    exact bare_polynomial_over_quadratic hg hQ d₀ d₁ j.toNat
  have hxq := hx.resolve_right hj
  have ha := sub_ne_zero.mpr hxq
  have e₁ : ∀ k : ℤ, (x-q)^(k+1) = (x-q)^k*(x-q) := by
    intro k; rw [zpow_add₀ ha, zpow_one]
  have e₂ : ∀ k : ℤ, (x-q)^(k+2) = (x-q)^k*(x-q)^2 := by
    intro k; rw [zpow_add₀ ha]; norm_cast
  by_cases hf : quadratic f g q = 0
  · by_cases hq : q = 0
    · obtain ⟨W,dW⟩ := bare_affine_power (j-2) (.inl hxq) hp
      refine ⟨_, (dW.div_const g).congr_deriv ?_⟩
      have he : quadratic f g x = g*(x-q)^2 := by rw [quadratic_at_affine_origin f g q x, hf, hq]; ring
      have e : (x-q)^j = (x-q)^(j-2)*(x-q)^2 := by rw [← e₂]; congr 1; omega
      rw [he,e]
      field_simp
    · obtain ⟨V,dV⟩ := bare_integer_over_quadratic hg hQ d₀ d₁ hp (j+1) (.inl hxq)
      obtain ⟨W,dW⟩ := bare_affine_power (j-1) (.inl hxq) hp
      refine ⟨_, ((dW.sub (dV.const_mul g)).div_const (2*g*q)).congr_deriv ?_⟩
      rw [show (x-q)^(j+1) = (x-q)^(j-1)*(x-q)^2 by rw [← e₂]; congr 1; omega,
        show (x-q)^j = (x-q)^(j-1)*(x-q) by rw [← e₁]; congr 1; omega]
      field_simp
      rw [quadratic_at_affine_origin f g q x, hf]
      ring
  · obtain ⟨U,dU⟩ := bare_integer_over_quadratic hg hQ d₀ d₁ hp (j+2) (.inl hxq)
    obtain ⟨V,dV⟩ := bare_integer_over_quadratic hg hQ d₀ d₁ hp (j+1) (.inl hxq)
    obtain ⟨W,dW⟩ := bare_affine_power j (.inl hxq) hp
    refine ⟨_, (((dW.sub (dU.const_mul g)).sub (dV.const_mul (2*g*q))).div_const
      (quadratic f g q)).congr_deriv ?_⟩
    rw [e₁,e₂]
    field_simp
    rw [quadratic_at_affine_origin f g q x]
    ring
termination_by affineOrderScore j
decreasing_by all_goals simp only [affineOrderScore]; split <;> split <;> omega

private theorem bare_affine_quadratic_child {f g e h x : K} (hg : g ≠ 0) (hh : h ≠ 0)
    (hQ : quadratic f g x ≠ 0)
    (d₀ : ∃ F, HasDerivAt F (1/quadratic f g x) x)
    (dx : ∃ F, HasDerivAt F (x/quadratic f g x) x)
    (hp : ∀ q, x ≠ q → ∃ F, HasDerivAt F ((x-q)⁻¹) x) (j : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ j) :
    ∃ F, HasDerivAt F ((e+h*x)^j*x / quadratic f g x) x := by
  let q := -e/h
  have hc : e+h*x = h*(x-q) := by dsimp [q]; field_simp; ring
  have hx' : x ≠ q ∨ 0 ≤ j := hx.imp_left (fun he eq => he (by rw [hc,eq,sub_self,mul_zero]))
  have d₁ : ∃ F, HasDerivAt F ((x-q)/quadratic f g x) x := by
    obtain ⟨U,dU⟩ := dx
    obtain ⟨V,dV⟩ := d₀
    exact ⟨_, (dU.sub (dV.const_mul q)).congr_deriv (by ring)⟩
  obtain ⟨U,dU⟩ := bare_integer_over_quadratic hg hQ d₀ d₁ (hp q) j hx'
  obtain ⟨V,dV⟩ := bare_integer_over_quadratic hg hQ d₀ d₁ (hp q) (j+1) (hx'.imp_right (by omega))
  refine ⟨_, ((dV.add (dU.const_mul q)).const_mul (h^j)).congr_deriv ?_⟩
  have he : (x-q)^(j+1) = (x-q)^j*(x-q) := by
    rcases hx' with ht | ht
    · rw [zpow_add₀ (sub_ne_zero.mpr ht),zpow_one]
    · lift j to ℕ using ht
      rw [← Int.natCast_succ, zpow_natCast, zpow_natCast, pow_succ]
  rw [hc,mul_zpow,he]
  ring

end Calculus
/-- Real K residuals are elementary at all regular points. The bare
quadratic inverse uses `ArcTan` when its two roots are not real. -/
theorem affine_quadratic_bare_child_real (f g e h x : ℝ) (j : ℤ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hQ : quadratic f g x ≠ 0) (hx : e+h*x ≠ 0 ∨ 0 ≤ j) :
    ∃ F, HasDerivAt F ((e+h*x)^j*x / quadratic f g x) x := by
  have dL : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : ℝ)
  have d₀ : ∃ F, HasDerivAt F (1/quadratic f g x) x := by
    by_cases hf : f = 0
    · have hz : x ≠ 0 := by intro e; simp [e,hf,quadratic] at hQ
      refine ⟨_, (affine_integer_primitive (0 : ℝ) 1 x (-2) (.inl (by simpa using hz))
        (by norm_num) |>.div_const g).congr_deriv ?_⟩
      simp only [Int.reduceNeg, zero_add, one_mul, hf, quadratic]
      rw [zpow_neg, zpow_ofNat]
      ring
    · exact real_quadratic_bare_reciprocal_covers hf hg hQ
  exact bare_affine_quadratic_child hg hh hQ d₀ (by
    simpa only [mul_one] using real_quadratic_log_first_pole_covers hg hQ dL)
    (fun q h => ⟨_, (Real.hasDerivAt_log (sub_ne_zero.mpr h)).comp x ((hasDerivAt_id' x).sub_const q) |>.congr_deriv
      (mul_one _)⟩) j hx

/-- Complex K residuals require no cuts in the bare input. Logarithms
used by rational integration are fixed locally at the evaluation point. -/
theorem affine_quadratic_bare_child_complex (f g e h x : ℂ) (j : ℤ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hQ : quadratic f g x ≠ 0) (hx : e+h*x ≠ 0 ∨ 0 ≤ j) :
    ∃ F, HasDerivAt F ((e+h*x)^j*x / quadratic f g x) x := by
  have dL : HasDerivAt (fun _ : ℂ => (1 : ℂ)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : ℂ)
  have d₀ : ∃ F, HasDerivAt F (1/quadratic f g x) x := by
    by_cases hf : f = 0
    · have hz : x ≠ 0 := by intro e; simp [e,hf,quadratic] at hQ
      refine ⟨_, (affine_integer_primitive (0 : ℂ) 1 x (-2) (.inl (by simpa using hz))
        (by norm_num) |>.div_const g).congr_deriv ?_⟩
      simp only [Int.reduceNeg, zero_add, one_mul, hf, quadratic]
      rw [zpow_neg, zpow_ofNat]
      ring
    · exact complex_quadratic_log_reciprocal_covers hf hg hQ dL
  exact bare_affine_quadratic_child hg hh hQ d₀ (by
    simpa only [mul_one] using complex_quadratic_log_first_pole_covers hg hQ dL)
    (fun q h => ⟨_, (complex_pole_log_chart (a := q) (hasDerivAt_id x) h).congr_deriv
      (by simp [one_div])⟩) j hx

/-- The real K parts rule closes at each regular non-simple-pole affine order. -/
theorem affine_power_log_non_simple_covers_real (a b c f g p e h x : ℝ) (m : ℤ)
    (hg : g ≠ 0) (hh : h ≠ 0) (hm : m ≠ -1) (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x) :
    ∃ F, HasDerivAt F ((e+h*x)^m * logFactor PowerExtension.real Real.log a b c 1 f g p x) x := by
  have hn : (m : ℝ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have hQ := PowerDerivativeLaws.real.ne_zero _ _ hD
  obtain ⟨U,dU⟩ := affine_quadratic_bare_child_real f g e h x (m+1) hg hh hQ (hx.imp_right (by omega))
  exact ⟨_, rubiExtension03_04AffinePowerLogParts_holds_real a b c f g p e h x m hx (mul_ne_zero hh hn) hD hW U dU⟩

/-- The complex K parts rule closes at each regular non-simple-pole affine order. -/
theorem affine_power_log_non_simple_covers_complex (a b c f g p e h x : ℂ) (m : ℤ)
    (hg : g ≠ 0) (hh : h ≠ 0) (hm : m ≠ -1) (hx : e+h*x ≠ 0 ∨ 0 ≤ m)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    ∃ F, HasDerivAt F ((e+h*x)^m * logFactor PowerExtension.complex Complex.log a b c 1 f g p x) x := by
  have hn : (m : ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have hQ := PowerDerivativeLaws.complex.ne_zero _ _ hD
  obtain ⟨U,dU⟩ := affine_quadratic_bare_child_complex f g e h x (m+1) hg hh hQ (hx.imp_right (by omega))
  exact ⟨_, rubiExtension03_04AffinePowerLogParts_holds_complex a b c f g p e h x m hx (mul_ne_zero hh hn) hD hW U dU⟩

end OSR.RubiExtension.Logarithms
