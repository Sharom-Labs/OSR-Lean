module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicNormalization

@[expose] public section

/-! # Cubic chart when the first radical is constant

No branch point needs to move to infinity. The square substitution leaves
`u T(u)` and the signed normalized variable is a constant multiple of `x`.
-/
namespace OSR.RubiExtension.Trinomials.ConstantConicCubic

open CubicNormalization (quad quad_pos)
open CubicChart CubicLegendre
open Real (sqrt)

noncomputable section

/-- The signed variable is a rescaling of `x`, including at `x = 0`. -/
theorem chart_data {a b c x : ℝ} (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) :
    let α := -b / (2 * c)
    let β := sqrt (4 * a * c - b ^ 2) / (2 * c)
    let L := distance 0 α β
    let g := scale c 0 α β
    let w := x / sqrt L
    let p := modulus c 0 α β
    0 < L ∧ 0 < g ∧ p < 1 ∧ L * w ^ 2 = x ^ 2 ∧
      g * radical p w * sqrt L = L * sqrt (quad a b c (x ^ 2)) := by
  intro α β L g w p
  have hβ : 0 < β := div_pos (Real.sqrt_pos.2 (sub_pos.2 hΔ)) (by positivity)
  have hL : 0 < L := by change 0 < sqrt ((0 - α) ^ 2 + β ^ 2); positivity
  have hL2 : L ^ 2 = α ^ 2 + β ^ 2 := by
    dsimp only [L, distance]
    rw [Real.sq_sqrt (by positivity), zero_sub, neg_sq]
  have hsL := Real.sqrt_pos.2 hL
  have hg : 0 < g := by change 0 < sqrt (|c| * L ^ 3); positivity
  have hg2 : g ^ 2 = c * L ^ 3 := by
    change sqrt (|c| * L ^ 3) ^ 2 = c * L ^ 3
    rw [Real.sq_sqrt (by positivity), abs_of_pos hc]
  have hp : p < 1 := (modulus_range hc.ne' hβ.ne').2
  have hR : 0 < radical p w := radical_pos hp
  have hR2 : radical p w ^ 2 = 1 + w ^ 4 - 2 * α / L * w ^ 2 := by
    have ho : orientation c = 1 := by rw [orientation, abs_of_pos hc, div_self hc.ne']
    dsimp only [radical, p]
    have hrad : 0 ≤ (1 + w ^ 2) ^ 2 - 4 * modulus c 0 α β * w ^ 2 := by
      by_contra! hbad
      have hzero := Real.sqrt_eq_zero_of_nonpos hbad.le
      exact hR.ne' hzero
    rw [Real.sq_sqrt hrad, modulus, ho]
    ring
  have ht : L * w ^ 2 = x ^ 2 := by
    dsimp only [w]
    rw [div_pow, Real.sq_sqrt hL.le]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hL.ne']
  have hT : 0 < quad a b c (x ^ 2) := quad_pos hc hΔ _
  have hcomp : c * ((x ^ 2 - α) ^ 2 + β ^ 2) = quad a b c (x ^ 2) := by
    dsimp only [α, β, quad]
    rw [div_pow (sqrt _), Real.sq_sqrt (sub_nonneg.2 hΔ.le)]
    field_simp [hc.ne']
    ring
  have hK : g * radical p w = sqrt L * sqrt (quad a b c (x ^ 2)) := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right
    · intro hh
      linarith [mul_pos hg hR, mul_pos hsL (Real.sqrt_pos.2 hT)]
    rw [mul_pow, hg2, hR2, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hT.le, ← hcomp, ← ht]
    field_simp [hL.ne']
    linear_combination hL2
  refine ⟨hL, hg, hp, ht, ?_⟩
  rw [hK, mul_right_comm, ← pow_two, Real.sq_sqrt hL.le]

/-- The constant weight is carried unchanged, including when it is a
non-half-integer power of the original constant binomial. -/
def numerator (a b c f M : ℝ) (j l : ℤ) (u : ℝ) : ℝ :=
  (f ^ 2) ^ j * u ^ j * M * quad a b c u ^ l / 2

/-- The signed variable remains regular even at the branch point `u = 0`. -/
theorem constant_pullback {a b c f M x : ℝ} {j l : ℤ} {F : ℝ → ℝ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) :
    let α := -b / (2 * c)
    let β := sqrt (4 * a * c - b ^ 2) / (2 * c)
    let L := distance 0 α β
    let g := scale c 0 α β
    let w := x / sqrt L
    let p := modulus c 0 α β
    HasDerivAt F ((L / g) * (2 / radical p w) * numerator a b c f M j l (L * w ^ 2)) w →
    HasDerivAt (fun v => F (v / sqrt L))
      ((f * x) ^ (2 * j) * M * quad a b c (x ^ 2) ^ l / sqrt (quad a b c (x ^ 2))) x := by
  intro α β L g w p hF
  obtain ⟨hL, hg, hp, ht, hyK⟩ := chart_data (x := x) hc hΔ
  change 0 < L at hL
  change 0 < g at hg
  change L * w ^ 2 = x ^ 2 at ht
  change g * radical p w * sqrt L = L * sqrt (quad a b c (x ^ 2)) at hyK
  have hsL := Real.sqrt_pos.2 hL
  have hR : 0 < radical p w := radical_pos hp
  have hT : 0 < quad a b c (x ^ 2) := quad_pos hc hΔ _
  rw [ht] at hF
  have hy := (hasDerivAt_id x).div_const (sqrt L)
  refine (hF.comp x hy).congr_deriv ?_
  have hK : (L / g) * (2 / radical p w) * (1 / sqrt L) = 2 / sqrt (quad a b c (x ^ 2)) := by
    field_simp [hg.ne', hR.ne', hsL.ne', (Real.sqrt_pos.2 hT).ne']
    linear_combination -hyK
  rw [mul_right_comm, hK]
  simp only [numerator, zpow_mul, zpow_ofNat, mul_pow, mul_zpow]
  ring

/-- A supplied Hermite identity with only branch poles leaves an affine
numerator. Combine its two moments with the signed algebraic correction. -/
theorem hermite_constant_binomial {a b c f M x h₀ h₁ A' : ℝ} {j l : ℤ} {A : ℝ → ℝ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) :
    let α := -b / (2 * c)
    let β := sqrt (4 * a * c - b ^ 2) / (2 * c)
    let L := distance 0 α β
    let g := scale c 0 α β
    let p := modulus c 0 α β
    let u := x ^ 2
    HasDerivAt A A' u →
    numerator a b c f M j l u =
      cubic c 0 α β u * A' + cubicSlope c 0 α β u * A u / 2 + (h₀ + h₁ * u) →
    HasDerivAt (fun v =>
      let w := v / sqrt L
      A (v ^ 2) * sheet c 0 α β w +
        (L / g) * (h₀ * first p (amplitude w) + L * h₁ * second p (amplitude w)))
      ((f * x) ^ (2 * j) * M * quad a b c (x ^ 2) ^ l / sqrt (quad a b c (x ^ 2))) x := by
  intro α β L g p u hA hDec
  have hβ : 0 < β := div_pos (Real.sqrt_pos.2 (sub_pos.2 hΔ)) (by positivity)
  have hσ : orientation c = 1 := by rw [orientation, abs_of_pos hc, div_self hc.ne']
  have hcoord (v : ℝ) : coordinate c 0 α β v = L * v ^ 2 := by simp [coordinate, hσ, L]
  let w := x / sqrt L
  have hsq (v : ℝ) : L * (v / sqrt L) ^ 2 = v ^ 2 := (chart_data (x := v) hc hΔ).2.2.2.1
  have hu : coordinate c 0 α β w = u := by rw [hcoord]; exact hsq x
  have hA' : HasDerivAt A A' (coordinate c 0 α β w) := hu.symm ▸ hA
  have hCorr := correction_pullback hc.ne' hβ.ne' hA'
  have hPoly := polynomial_pullback (h₀ := h₀) (h₁ := h₁) (w := w) (r := 0) (α := α) hc.ne' hβ.ne'
  have H := hCorr.fun_add hPoly
  rw [hu, hσ, one_mul, zero_mul, add_zero, zero_add] at H
  have hF := H.congr_deriv (g' := (L / g) * (2 / radical p w) * numerator a b c f M j l (L * w ^ 2)) (by
    rw [show L * w ^ 2 = u from hsq x, hDec]
    ring)
  refine ((constant_pullback hc hΔ) hF).congr_of_eventuallyEq (.of_forall fun v => ?_)
  dsimp only
  rw [hcoord, hsq]

end

end OSR.RubiExtension.Trinomials.ConstantConicCubic
