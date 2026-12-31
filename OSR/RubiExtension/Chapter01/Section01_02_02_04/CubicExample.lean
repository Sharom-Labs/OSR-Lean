module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicNormalization

@[expose] public section

namespace OSR.RubiExtension.Trinomials

open CubicNormalization CubicChart CubicLegendre
open Real (sqrt)

noncomputable section

/-- The quartic with a conjugate pair and a nonbranch pole, including the
regular origin. The algebraic correction and remainder are in `u`, before
the signed pullback. -/
theorem unsplit_double_radical_example (x : ℝ) :
    let A : ℝ → ℝ := fun u => 1 / (4 * u ^ 2) + 1 / (8 * u)
    let q := orientation (-2) * distance 1 (1 / 2) (1 / 2)
    let g := scale (-2) 1 (1 / 2) (1 / 2)
    let m := modulus (-2) 1 (1 / 2) (1 / 2)
    let s := -1 / q
    ∃ J ∈ [minusOne m, plusOne m, negative m s, positive m s],
      HasDerivAt (fun v =>
        let w := signed 1 1 1 (1 / 2) (1 / 2) v
        let φ := amplitude w
        A (reciprocal 1 1 v) * sheet (-2) 1 (1 / 2) (1 / 2) w +
          (q / g) * (-first m φ / 8 + q * second m φ / 8 - 3 / (16 * q) * J φ))
        (sqrt (1 + x ^ 2) * sqrt (1 + x ^ 4)) x := by
  intro A q g m s
  let u := reciprocal 1 1 x
  have hu : 0 < u := by unfold u reciprocal linear; positivity
  have hD : 0 < linear 1 1 (x ^ 2) := by unfold linear; positivity
  have ha : HasDerivAt A (-1 / (2 * u ^ 3) - 1 / (8 * u ^ 2)) u := by
    have h₁ := (hasDerivAt_const u (1 : ℝ)).fun_div ((hasDerivAt_pow 2 u).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hu.ne'))
    have h₂ := (hasDerivAt_const u (1 : ℝ)).fun_div ((hasDerivAt_id u).const_mul 8)
      (mul_ne_zero (by norm_num) hu.ne')
    refine (h₁.fun_add h₂).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hu.ne']
    ring
  have hDec : numerator 1 0 1 1 1 1 0 1 1 u =
      cubic (-2) 1 (1 / 2) (1 / 2) u * (-1 / (2 * u ^ 3) - 1 / (8 * u ^ 2)) +
      cubicSlope (-2) 1 (1 / 2) (1 / 2) u * A u / 2 + (-1 / 4 + 1 / 8 * u + (-3 / 16) / u) := by
    unfold numerator cubic cubicSlope A anchor quad
    simp only [zpow_zero, zpow_one]
    field_simp [hu.ne']
    ring
  have h := hermite_terminal (a := 1) (b := 0) (c := 1) (d := 1) (e := 1) (f := 1)
    (h₀ := -1 / 4) (h₁ := 1 / 8) (h₂ := -3 / 16) (j := 0) (k := 1) (l := 1)
    (A := A) (A' := -1 / (2 * u ^ 3) - 1 / (8 * u ^ 2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD
  dsimp only at h
  rw [show -(1 : ℝ) * quad 1 0 1 (anchor 1 1) = -2 by norm_num [quad, anchor],
    show (1 : ℝ) / 1 = 1 by norm_num,
    show center 1 0 1 (anchor 1 1) = 1 / 2 by norm_num [center, quad, anchor],
    show height 1 0 1 (anchor 1 1) = 1 / 2 by
      unfold height
      rw [show (4 : ℝ) * 1 * 1 - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [quad, anchor]] at h
  obtain ⟨J, hJ, hF⟩ := h ha hDec
  refine ⟨J, hJ, ?_⟩
  refine (hF.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun v => by dsimp only [q, m, g]; ring
  · simp only [quad, linear, mul_one, one_mul, zero_mul, add_zero, ← pow_mul, Nat.reduceMul, mul_zero,
      zpow_zero, zpow_one]
    have h₁ := Real.sq_sqrt hD.le
    simp only [linear, one_mul] at h₁
    have h₂ := Real.sq_sqrt (show 0 ≤ 1 + x ^ 4 by positivity)
    apply (div_eq_iff (mul_ne_zero (Real.sqrt_pos.2 (show 0 < 1 + x ^ 2 by positivity)).ne'
      (Real.sqrt_pos.2 (show 0 < 1 + x ^ 4 by positivity)).ne')).2
    rw [← pow_two, mul_pow, h₁, h₂]

/-- A family of unsplit examples covering all four pole guards. The only
pole after substitution is simple, so there is no algebraic correction. -/
theorem simple_pole_examples {e β x : ℝ} (he : e ≠ 0) (hβ : 0 < β) (hx : 0 < 1 + e * x ^ 2) :
    let a := β ^ 2 / e ^ 2
    let b := 2 * β ^ 2 / e
    let c := e ^ 2 + β ^ 2
    let m := modulus (-1) e e β
    let q := -β
    let g := scale (-1) e e β
    let s := e / β
    ∃ J ∈ [minusOne m, plusOne m, negative m s, positive m s],
      HasDerivAt (fun v =>
        let φ := amplitude (signed 1 e e e β v)
        (q / g) * ((1 / (2 * e)) * first m φ - (1 / (2 * q)) * J φ))
        (x ^ 2 / (sqrt (1 + e * x ^ 2) * sqrt (quad a b c (x ^ 2)))) x := by
  intro a b c m q g s
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : 0 < linear 1 e (x ^ 2) := hx
  have hΔeq : 4 * a * c - b ^ 2 = (2 * β) ^ 2 := by
    dsimp [a, b, c]
    field_simp [he]
    ring
  have hΔ : b ^ 2 < 4 * a * c := by
    apply sub_pos.mp
    rw [hΔeq]
    positivity
  have hT : quad a b c (anchor 1 e) = 1 := by
    dsimp [quad, a, b, c, anchor]
    field_simp [he]
    ring
  have hα : center a b c (anchor 1 e) = e := by
    unfold center
    rw [hT]
    dsimp [a, b, c, anchor]
    field_simp [he]
    ring
  have hh : height a b c (anchor 1 e) = β := by
    rw [height, hT, hΔeq, Real.sqrt_sq (by positivity)]
    ring
  have hq : orientation (-1) * distance e e β = q := by
    simp [orientation, distance, Real.sqrt_sq hβ.le, q]
  have h := reduced_terminal (a := a) (b := b) (c := c) (e := e) (d := 1)
    (h₀ := 1 / (2 * e)) (h₁ := 0) (h₂ := -1 / 2) hc hΔ one_ne_zero he hD
  dsimp only at h
  rw [hT, mul_one, div_one, hα, hh, hq, show -e / q = s by simp [q, s]] at h
  obtain ⟨J, hJ, hF⟩ := h
  refine ⟨J, hJ, (hF.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · dsimp only [m, g]
    ring
  · let Z := sqrt (linear 1 e (x ^ 2)) * sqrt (quad a b c (x ^ 2))
    have hZ : Z ≠ 0 := mul_ne_zero (Real.sqrt_pos.2 hD).ne'
      (Real.sqrt_pos.2 (quad_pos hc hΔ _)).ne'
    change (1 / (2 * e) + 0 * reciprocal 1 e x + (-1 / 2) / reciprocal 1 e x) * (-2 / Z) = x ^ 2 / Z
    rw [show (-1 / 2 : ℝ) / reciprocal 1 e x = -(linear 1 e (x ^ 2)) / (2 * e) by
      unfold reciprocal; field_simp [he, hD.ne']]
    unfold linear
    field_simp [he, hZ]
    ring

/-- The real unsplit portion of work problem 37893, with a general quadratic
in `x²`. Only the simple pole remains, and the center is regular when `d > 0`. -/
theorem unsplit_binomial_over_quartic {a b c d e x : ℝ}
    (hc : 0 < c) (hΔ : b ^ 2 < 4 * a * c) (hd : d ≠ 0) (he : e ≠ 0)
    (hD : 0 < linear d e (x ^ 2)) :
    let τ := anchor d e
    let C := -d * quad a b c τ
    let r := e / d
    let α := center a b c τ
    let β := height a b c τ
    let k := modulus C r α β
    let q := orientation C * distance r α β
    let s := -r / q
    ∃ J ∈ [minusOne k, plusOne k, negative k s, positive k s],
      HasDerivAt (fun v => -(e / (2 * scale C r α β)) * J (amplitude (signed d e r α β v)))
        (sqrt (linear d e (x ^ 2)) / sqrt (quad a b c (x ^ 2))) x := by
  intro τ C r α β k q s
  have hq : q ≠ 0 := by
    have hC : C ≠ 0 := mul_ne_zero (neg_ne_zero.2 hd) (quad_pos hc hΔ τ).ne'
    have hβ := height_pos (a := a) (b := b) (c := c) (t := τ) hc hΔ
    have hL : 0 < distance r α β := by unfold distance; positivity
    exact mul_ne_zero (div_ne_zero hC (abs_ne_zero.2 hC)) hL.ne'
  obtain ⟨J, hJ, hF⟩ := reduced_terminal (h₀ := 0) (h₁ := 0) (h₂ := -e / 2)
    hc hΔ hd he hD
  refine ⟨J, hJ, (hF.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · symm
    change q / scale C r α β * ((0 + r * 0) * first k (amplitude (signed d e r α β v)) +
      q * 0 * second k (amplitude (signed d e r α β v)) +
      (-e / 2 / q) * J (amplitude (signed d e r α β v))) = _
    field_simp [hq]
    ring
  · change (0 + 0 * reciprocal d e x + (-e / 2) / reciprocal d e x) *
      (-2 / (sqrt (linear d e (x ^ 2)) * sqrt (quad a b c (x ^ 2)))) = _
    have hU : (-e / 2) / reciprocal d e x = -(linear d e (x ^ 2)) / 2 := by
      unfold reciprocal
      field_simp [he, hD.ne']
    rw [hU]
    have hY := Real.sqrt_pos.2 hD
    field_simp [hY.ne', (Real.sqrt_pos.2 (quad_pos hc hΔ _)).ne']
    rw [Real.sq_sqrt hD.le]
    ring


end

end OSR.RubiExtension.Trinomials
