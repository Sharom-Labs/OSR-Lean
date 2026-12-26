module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem normalized_cube_root_slope {K : Type} [Field K] [CharZero K]
    {u R S B y : K} (hR : R ^ 3 = 1 - u) (hS : S ^ 3 = 1 + u) (hB : B ^ 3 = 2)
    (hy : y = R ^ 2 * (B * S)⁻¹) (r0 : R ≠ 0) (s0 : S ≠ 0)
    (j0 : 3 + u ^ 2 ≠ 0) (h0 : 1 + y ≠ 0) (d0 : y ^ 2 - y + 1 ≠ 0) :
    let Y' := -(y * (3 + u) * (3 * ((1 - u) * (1 + u)))⁻¹);
    -(3 * 2⁻¹) * Y' * (y ^ 2 - y + 1)⁻¹ + u * (3 + u ^ 2)⁻¹ -
      (3 * 2⁻¹) * (3⁻¹ * (1 + u)⁻¹ + Y' * (1 + y)⁻¹) =
        B ^ 2 * (3 + u) * (R * S * (3 + u ^ 2))⁻¹ := by
  have b0 : B ≠ 0 := by intro h; norm_num [h] at hB
  have u0 : 1 - u ≠ 0 := hR ▸ pow_ne_zero 3 r0
  have v0 : 1 + u ≠ 0 := hS ▸ pow_ne_zero 3 s0
  have j : (1 + y ^ 3) * (2 * (1 + u)) = 3 + u ^ 2 := by
    rw [hy, mul_pow, inv_pow, mul_pow, hB, hS, show (R ^ 2) ^ 3 = (R ^ 3) ^ 2 by ring, hR]
    field_simp [h0, d0, u0, v0]
    ring
  have j' : (1 + y) * (y ^ 2 - y + 1) = 1 + y ^ 3 := by ring
  have y' : 2 * y * R * S = B ^ 2 * (1 - u) := by
    rw [hy, ← hR]
    field_simp [h0, d0, u0, v0]
    rw [hB]
  dsimp only
  have first : -(3 * 2⁻¹) * (-(y * (3 + u) * (3 * ((1 - u) * (1 + u)))⁻¹)) * (y ^ 2 - y + 1)⁻¹ -
      (3 * 2⁻¹) * ((-(y * (3 + u) * (3 * ((1 - u) * (1 + u)))⁻¹)) * (1 + y)⁻¹) =
      y * (3 + u) * (y ^ 2 + 2) * ((1 - u) * (3 + u ^ 2))⁻¹ := by
    rw [← j, ← j']
    have d1 : 1 - y + y ^ 2 ≠ 0 := by convert d0 using 1; ring
    field_simp [h0, d0, d1, u0, v0]
    ring_nf
    field_simp [d1]
    ring
  have second : y * (3 + u) * (y ^ 2 + 2) * ((1 - u) * (3 + u ^ 2))⁻¹ +
      u * (3 + u ^ 2)⁻¹ - (3 * 2⁻¹) * (3⁻¹ * (1 + u)⁻¹) =
      2 * y * (3 + u) * ((1 - u) * (3 + u ^ 2))⁻¹ := by
    field_simp [h0, d0, u0, v0]
    linear_combination (3 + u) * j
  calc
    _ = 2 * y * (3 + u) * ((1 - u) * (3 + u ^ 2))⁻¹ := by linear_combination first + second
    _ = _ := by field_simp [j0, u0, r0, s0]; linear_combination (3 + u) * y'

/-- The primitive shared by the two quadratic cube-root rules, with arbitrary scaling under the first logarithm. -/
theorem hasDerivAt_quadratic_cube_root_arctan_log {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I)
    {u B D J : K} (hB : B ^ 3 = 2) (hD : D ^ 2 = 3)
    (hR : P.powDefined (1 - u) (1 * 3⁻¹)) (hS : P.powDefined (1 + u) (1 * 3⁻¹))
    (log₁ log₂ : K → K)
    (hJ : 3 + u ^ 2 ≠ 0) (j0 : J ≠ 0)
    (dJ : HasDerivAt log₁ (J * (3 + u ^ 2))⁻¹ (J * (3 + u ^ 2))) :
    let R (v : K) := P.pow (1 - v) (1 * 3⁻¹)
    let S (v : K) := P.pow (1 + v) (1 * 3⁻¹)
    let Y (v : K) := R v ^ 2 * (B * S v)⁻¹
    let W (v : K) := B * S v * (1 + Y v)
    let Z (v : K) := (1 - 2 * Y v) * D⁻¹
    W u ≠ 0 → HasDerivAt log₂ (W u)⁻¹ (W u) → I.arctanDefined (Z u) →
    HasDerivAt (fun v => D * I.arctan (Z v) + 2⁻¹ * log₁ (J * (3 + v ^ 2)) - (3 * 2⁻¹) * log₂ (W v))
      (B ^ 2 * (3 + u) * (R u * S u * (3 + u ^ 2))⁻¹) u := by
  dsimp only
  let R (v : K) := P.pow (1 - v) (1 * 3⁻¹)
  let S (v : K) := P.pow (1 + v) (1 * 3⁻¹)
  let Y (v : K) := R v ^ 2 * (B * S v)⁻¹
  let W (v : K) := B * S v * (1 + Y v)
  let Z (v : K) := (1 - 2 * Y v) * D⁻¹
  intro w0 dw ha
  change W u ≠ 0 at w0
  change HasDerivAt log₂ (W u)⁻¹ (W u) at dw
  change I.arctanDefined (Z u) at ha
  have b0 : B ≠ 0 := by intro h; norm_num [h] at hB
  have d0 : D ≠ 0 := by intro h; norm_num [h] at hD
  have ru := L.pow.ne_zero _ _ hR
  have su := L.pow.ne_zero _ _ hS
  have cube (z : K) (hz : P.powDefined z (1 * 3⁻¹)) : P.pow z (1 * 3⁻¹) ^ 3 = z := by
    have h := (L.alg.mul_int z (1 * 3⁻¹) 3 hz).2
    rw [show (1 * 3⁻¹ : K) * ((3 : ℤ) : K) = 1 by norm_num, L.pow.pow_one] at h
    simpa using h.symm
  have r3 := cube _ hR
  have r0 := L.alg.ne_zero _ _ hR
  have s3 := cube _ hS
  have s0 := L.alg.ne_zero _ _ hS
  have dl : HasLogarithmicDerivativeAsLeftFactorAt (fun v : K => 1 - v) (-(1 - u)⁻¹) u := by
    convert HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt ru ((hasDerivAt_id' u).const_sub 1) using 1
    ring
  have dr : HasLogarithmicDerivativeAsLeftFactorAt (fun v : K => 1 + v) ((1 + u)⁻¹) u := by
    simpa using HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt su ((hasDerivAt_id' u).const_add 1)
  have dR := dl.pow L.pow hR r0
  have dS := dr.pow L.pow hS s0
  have dB : HasLogarithmicDerivativeAsLeftFactorAt (fun _ : K => B) 0 u := ⟨b0, by simpa only [zero_mul] using hasDerivAt_const u B⟩
  let Y' := -(Y u * (3 + u) * (3 * ((1 - u) * (1 + u)))⁻¹)
  have dY : HasDerivAt Y Y' u := by
    have h := ((dR.mul dR).mul ((dB.mul dS).inv)).deriv
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · change _ * (R u * R u * (B * S u)⁻¹) = Y'
      dsimp only [Y', Y]
      field_simp [ru, su, b0, s0]
      ring
    · dsimp only [Y, R, S]; ring
  have y0 : 1 + Y u ≠ 0 := right_ne_zero_of_mul w0
  have dW := (((dB.mul dS).deriv).mul (dY.const_add 1)).congr_deriv
    (show (0 + (1 * 3⁻¹) * (1 + u)⁻¹) * (B * S u) * (1 + Y u) + B * S u * Y' =
      (3⁻¹ * (1 + u)⁻¹ + Y' * (1 + Y u)⁻¹) * W u by
      dsimp only [W]; field_simp [y0]; ring)
  have dlnW := (dw.comp u dW).congr_deriv
    (show (W u)⁻¹ * ((3⁻¹ * (1 + u)⁻¹ + Y' * (1 + Y u)⁻¹) * W u) =
      3⁻¹ * (1 + u)⁻¹ + Y' * (1 + Y u)⁻¹ by field_simp [w0])
  have dArg : HasDerivAt Z (-(2 * Y') * D⁻¹) u := (((dY.const_mul 2).const_sub 1).mul_const D⁻¹)
  have arg : 1 + Z u ^ 2 = 4 * 3⁻¹ * (Y u ^ 2 - Y u + 1) := by
    dsimp only [Z]; rw [mul_pow, inv_pow, hD]; ring
  have fac : Y u ^ 2 - Y u + 1 ≠ 0 := fun e => A.ne _ ha (by rw [arg, e, mul_zero])
  have dAt := (((A.arctan _ ha).comp u dArg).const_mul D).congr_deriv
    (show D * ((1 + Z u ^ 2)⁻¹ * (-(2 * Y') * D⁻¹)) = -(3 * 2⁻¹) * Y' * (Y u ^ 2 - Y u + 1)⁻¹ by
      rw [arg]; field_simp [fac, d0]; ring)
  have dQ : HasDerivAt (fun v : K => J * (3 + v ^ 2)) (J * (2 * u)) u := by
    simpa using (((hasDerivAt_id' u).fun_pow 2).const_add 3).const_mul J
  have dlnQ := ((dJ.comp u dQ).const_mul 2⁻¹).congr_deriv
    (show 2⁻¹ * ((J * (3 + u ^ 2))⁻¹ * (J * (2 * u))) = u * (3 + u ^ 2)⁻¹ by field_simp [j0, hJ])
  exact (((dAt.add dlnQ).sub (dlnW.const_mul (3 * 2⁻¹)))).congr_deriv
    (normalized_cube_root_slope r3 s3 hB rfl r0 s0 hJ y0 fac)

/-- Real form: use absolute values under the logarithms, without a sign restriction on `J`. -/
theorem hasDerivAt_real_quadratic_cube_root_arctan_log (E : HeadInterpretation ℝ) {u J : ℝ}
    (hu : 0 < 1 - u) (hv : 0 < 1 + u) (j0 : J ≠ 0) :
    let B : ℝ := 2 ^ (1 * 3⁻¹ : ℝ)
    let D : ℝ := √3
    let R (v : ℝ) := (1 - v) ^ (1 * 3⁻¹ : ℝ)
    let S (v : ℝ) := (1 + v) ^ (1 * 3⁻¹ : ℝ)
    HasDerivAt (fun v => D * Real.arctan (D⁻¹ + -B ^ 2 * (R v ^ 2) * (D * S v)⁻¹) +
      2⁻¹ * Real.log (J * (3 + v ^ 2)) - (3 * 2⁻¹) * Real.log (R v ^ 2 + B * S v))
      (B ^ 2 * (3 + u) * (R u * S u * (3 + u ^ 2))⁻¹) u := by
  let B : ℝ := 2 ^ (1 * 3⁻¹ : ℝ)
  let D : ℝ := √3
  let R (v : ℝ) := (1 - v) ^ (1 * 3⁻¹ : ℝ)
  let S (v : ℝ) := (1 + v) ^ (1 * 3⁻¹ : ℝ)
  have hB : B ^ 3 = 2 := (rpow_thirds (by norm_num : (0 : ℝ) < 2)).1
  have b0 : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hD : D ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have d0 : D ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have q0 : 3 + u ^ 2 ≠ 0 := by positivity
  have w0 : B * S u * (1 + R u ^ 2 * (B * S u)⁻¹) ≠ 0 := by
    have hs : 0 < S u := Real.rpow_pos_of_pos hv _
    positivity
  have dJ := Real.hasDerivAt_log (mul_ne_zero j0 q0)
  have dW := Real.hasDerivAt_log w0
  have d := hasDerivAt_quadratic_cube_root_arctan_log (InterpretationLaws.realWithHeads E)
    (ArctanDerivativeLaws.real_with_heads E) (u := u) (J := J) hB hD
    ((real_with_heads_pow_defined_thirds E _).1.mpr hu) ((real_with_heads_pow_defined_thirds E _).1.mpr hv)
    Real.log Real.log q0 j0 dJ w0 dW trivial
  refine d.congr_of_eventuallyEq ?_
  have dh : ∀ᶠ v in 𝓝 u, 0 < 1 + v :=
    continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id) hv
  filter_upwards [dh] with v hv
  have hs : 0 < S v := Real.rpow_pos_of_pos hv _
  have eqZ : D⁻¹ + -B ^ 2 * (R v ^ 2) * (D * S v)⁻¹ = (1 - 2 * (R v ^ 2 * (B * S v)⁻¹)) * D⁻¹ := by
    field_simp [b0.ne', hs.ne', d0]
    linear_combination -(R v ^ 2) * hB
  have eqW : R v ^ 2 + B * S v = B * S v * (1 + R v ^ 2 * (B * S v)⁻¹) := by
    field_simp [b0.ne', hs.ne']; ring
  change D * Real.arctan _ + 2⁻¹ * Real.log _ - (3 * 2⁻¹) * Real.log _ =
    D * Real.arctan _ + 2⁻¹ * Real.log _ - (3 * 2⁻¹) * Real.log _
  rw [eqZ, eqW]
  rfl

end OSR.Toolkit
