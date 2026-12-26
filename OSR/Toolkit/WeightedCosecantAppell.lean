module

public import OSR.Toolkit.AppellF1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section

namespace OSR.Toolkit

/-- The Appell primitive along a quadratic ray, including its centre. -/
theorem hasDerivAt_appellF1_quadratic {k l b c u : ℝ} {n : ℕ}
    (hn : 0 < n) (hk : k * u ^ 2 < 1) (hl : l * u ^ 2 < 1) :
    HasDerivAt (fun v : ℝ => v ^ n / n * realAppellF1 (n / 2) b c (k * v ^ 2) (l * v ^ 2))
      (u ^ (n - 1) * ((1 - k * u ^ 2) ^ (-b) * (1 - l * u ^ 2) ^ (-c))) u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : ¬ IsNonpositiveInteger ((n : ℝ) / 2) := by
    rintro ⟨j, hj⟩
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  obtain ⟨d, hd, he⟩ := realAppellF1_deriv (b₁ := b) (b₂ := c) (s := u ^ 2) hA (.inl hk) (.inl hl)
  refine (((hasDerivAt_pow n u).div_const (n : ℝ)).fun_mul
    (hd.comp (h := fun v : ℝ => v ^ 2) u (hasDerivAt_pow 2 u))).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [show u ^ n = u ^ (n - 1) * u by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  have hn₀ := hn'.ne'
  field_simp [hn₀]
  simp only [mul_comm (u ^ 2) l, mul_comm (u ^ 2) k]
  linear_combination 2 * u ^ (n - 1) * he

/-- The Appell primitive along a linear ray of positive variable, without a parameter pole. -/
theorem hasDerivAt_appellF1_linear {k l b c u n : ℝ}
    (hu : 0 < u) (hn : ¬ IsNonpositiveInteger n) (hk : k * u < 1) (hl : l * u < 1) :
    HasDerivAt (fun v : ℝ => v ^ n / n * realAppellF1 n b c (k * v) (l * v))
      (u ^ (n - 1) * ((1 - k * u) ^ (-b) * (1 - l * u) ^ (-c))) u := by
  obtain ⟨d, hd, he⟩ := realAppellF1_deriv hn (.inl hk) (.inl hl)
  have hn₀ : n ≠ 0 := fun h => hn ⟨0, by simpa using h⟩
  refine (((Real.hasDerivAt_rpow_const (p := n) (Or.inl hu.ne')).div_const n).fun_mul hd).congr_deriv ?_
  have hp : u ^ n = u ^ (n - 1) * u := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  change n * u ^ (n - 1) / n * realAppellF1 n b c (k*u) (l*u) + u ^ n / n * d = _
  calc
    _ = u ^ (n - 1) * ((u * d + n * realAppellF1 n b c (k*u) (l*u)) / n) := by
      rw [hp]
      ring
    _ = _ := by rw [he, mul_div_cancel_left₀ _ hn₀]

/-- On either sine half-wave the signed square root of `σ csc θ - 1` is smooth,
including the extremum. -/
theorem hasDerivAt_signed_cosecant_root {e f t σ : ℝ}
    (hσ : σ ^ 2 = 1) (hs : 0 < σ * Real.sin (e + f * t)) :
    let z := fun v => (Real.sin (e + f * v))⁻¹
    let u := fun v => Real.cot (e + f * v) / √(1 + σ * z v)
    u t ^ 2 = σ * z t - 1 ∧ HasDerivAt u (-f / 2 * (1 + u t ^ 2) * √(2 + u t ^ 2)) t := by
  dsimp only
  let θ := e + f * t
  let s := Real.sin θ
  let z := s⁻¹
  let q := Real.cot θ
  let R := √(1 + σ * z)
  have hs₀ : s ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hz : 0 < σ * z := by
    dsimp only [z]; rw [← div_eq_mul_inv]
    have he : σ / s = (σ * s) / s ^ 2 := by field_simp [hs₀]
    rw [he]
    exact div_pos hs (sq_pos_of_ne_zero hs₀)
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hR₂ : R ^ 2 = 1 + σ * z := Real.sq_sqrt (by linarith)
  have hq : q ^ 2 = z ^ 2 - 1 := by
    dsimp only [q, z]; rw [Real.cot_eq_cos_div_sin]; change (Real.cos θ / s)^2 = s⁻¹ ^ 2 - 1
    field_simp [hs₀]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hqs : (q / R)^2 = σ*z-1 := by
    rw [div_pow, hq, hR₂]; apply (div_eq_iff (by linarith : 1 + σ*z ≠ 0)).2
    linear_combination -z^2 * hσ
  refine ⟨hqs, ?_⟩
  have du : HasDerivAt (fun v : ℝ => e + f * v) f t := by convert ((hasDerivAt_id t).const_mul f).const_add e using 1 <;> simp [add_comm]
  have ds := (Real.hasDerivAt_sin θ).comp t du
  have dc := (Real.hasDerivAt_cos θ).comp t du
  have dz : HasDerivAt (fun v => (Real.sin (e + f * v))⁻¹) (-f*z*q) t := by
    refine (ds.inv hs₀).congr_deriv ?_
    change -(Real.cos θ * f) / s ^ 2 = -f * z * q
    dsimp only [q, z]; rw [Real.cot_eq_cos_div_sin]
    change _ = -f * s⁻¹ * (Real.cos θ / s)
    field_simp [hs₀]
  have dq : HasDerivAt (fun v => Real.cot (e + f * v)) (-f*z^2) t := by
    simp only [Real.cot_eq_cos_div_sin]
    refine (dc.div ds hs₀).congr_deriv ?_
    change (-s * f * s - Real.cos θ * (Real.cos θ * f)) / s ^ 2 = _
    dsimp only [z]; field_simp [hs₀]; linear_combination -f * Real.sin_sq_add_cos_sq θ
  have dR := ((dz.const_mul σ).const_add 1).sqrt (by change 1 + σ*z ≠ 0; linarith)
  refine (dq.div dR hR.ne').congr_deriv ?_
  change (-f*z^2*R - q*(σ*(-f*z*q)/(2*R)))/R^2 = -f/2*(1+(q/R)^2)*√(2+(q/R)^2)
  rw [hqs, show 2+(σ*z-1)=1+σ*z by ring, ← show R = √(1+σ*z) from rfl]
  field_simp [hR.ne']
  rw [hq, show R ^ 4 = (R ^ 2)^2 by ring, hR₂]
  linear_combination f*z^2*(2+σ*z) * hσ

end OSR.Toolkit
