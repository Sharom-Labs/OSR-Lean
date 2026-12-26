module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogarithmicDerivative

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.ComplexCubeRootQuotient
public import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.OppositeArguments
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.VariesQuadratic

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

/-- Positive real scaling does not change which side of the principal cut a number lies on. -/
theorem quadratic_cube_root_positive_scale {a w : ℂ} (ha : a.im = 0) (hp : 0 < a.re) :
    (a * w ∈ Complex.slitPlane ↔ w ∈ Complex.slitPlane) ∧
      ∀ p : ℂ, (a * w) ^ p = a ^ p * w ^ p := by
  have ea : a = (a.re : ℂ) := Complex.ext rfl (by simpa using ha)
  refine ⟨?_, fun p => ?_⟩
  · rw [ea, Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_pos_iff_of_pos_left hp, mul_ne_zero_iff, and_iff_right hp.ne']
  · have harg : a.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hp.le, ha⟩
    exact Complex.mul_cpow (by simpa [harg] using
      (And.intro (Complex.neg_pi_lt_arg w) (Complex.arg_le_pi w))) p

/-- Opposite imaginary parts of the two linear factors preserve the principal product of cube roots. -/
theorem complex_split_one_sub_sq_third {v : ℂ} (h : (1 - v ^ 2) ∈ Complex.slitPlane) :
    1 - v ∈ Complex.slitPlane ∧ 1 + v ∈ Complex.slitPlane ∧
    (1 - v ^ 2) ^ (1 * 3⁻¹ : ℂ) = (1 - v) ^ (1 * 3⁻¹ : ℂ) * (1 + v) ^ (1 * 3⁻¹ : ℂ) := by
  have hp : (1 + v) * (1 - v) ∈ Complex.slitPlane := by convert h using 1; ring
  have h' : ((1 : ℂ) + (1 : ℝ) * v) * ((1 : ℝ) * (1 : ℂ)⁻¹ + (-1 : ℝ) * ((1 : ℝ) : ℂ)⁻¹ * v) ∈ Complex.slitPlane := by
    push_cast; simpa [sub_eq_add_neg] using hp
  obtain ⟨hu, hv, he⟩ := mul_cpow_of_opposite_linear_factors (a := 1) (c := -1) (d := 1) (e := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) v (1 * 3⁻¹) h'
  norm_num at hu hv he
  refine ⟨by simpa [sub_eq_add_neg] using hv, hu, ?_⟩
  rw [show 1 - v ^ 2 = (1 + v) * (1 - v) by ring, mul_comm ((1 - v) ^ (1 * 3⁻¹ : ℂ))]
  simpa [sub_eq_add_neg] using he

/-- Principal complex arctangent and logarithms give the normalized primitive off their cuts. -/
theorem hasDerivAt_complex_quadratic_cube_root_arctan_log (E : HeadInterpretation ℂ) {u J : ℂ}
    (hu : 1 - u ∈ Complex.slitPlane) (hv : 1 + u ∈ Complex.slitPlane)
    (hJ : J * (3 + u ^ 2) ∈ Complex.slitPlane) :
    let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
    let D : ℂ := ComplexFunctions.sqrt 3
    let R (v : ℂ) := (1 - v) ^ (1 * 3⁻¹ : ℂ)
    let S (v : ℂ) := (1 + v) ^ (1 * 3⁻¹ : ℂ)
    let Z (v : ℂ) := D⁻¹ + -B ^ 2 * R v ^ 2 * (D * S v)⁻¹
    (R u ^ 2 + B * S u) ∈ Complex.slitPlane → 1 + Z u ^ 2 ∈ Complex.slitPlane →
    HasDerivAt (fun v => D * (complexAwayFromLogCut E).arctan (Z v) +
      2⁻¹ * Complex.log (J * (3 + v ^ 2)) - (3 * 2⁻¹) * Complex.log (R v ^ 2 + B * S v))
      (B ^ 2 * (3 + u) * (R u * S u * (3 + u ^ 2))⁻¹) u := by
  let B : ℂ := 2 ^ (1 * 3⁻¹ : ℂ)
  let D : ℂ := ComplexFunctions.sqrt 3
  let R (v : ℂ) := (1 - v) ^ (1 * 3⁻¹ : ℂ)
  let S (v : ℂ) := (1 + v) ^ (1 * 3⁻¹ : ℂ)
  change (R u ^ 2 + B * S u) ∈ Complex.slitPlane → _
  intro hw hz
  have hB : B ^ 3 = 2 := by simpa only [B, one_mul] using
    (complex_third_power_and_derivative (hasDerivAt_const u (2 : ℂ)) (by norm_num [Complex.mem_slitPlane_iff])).1
  have b0 : B ≠ 0 := by intro he; norm_num [he] at hB
  have hD : D ^ 2 = 3 := by dsimp only [D]; rw [complex_sqrt_three, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have d0 : D ≠ 0 := by intro he; norm_num [he] at hD
  have w0 := Complex.slitPlane_ne_zero hw
  have j0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hJ)
  have q0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hJ)
  have eqW (v : ℂ) (hs : S v ≠ 0) : R v ^ 2 + B * S v = B * S v * (1 + R v ^ 2 * (B * S v)⁻¹) := by
    field_simp [b0, hs]; ring
  have eqZ (v : ℂ) (hs : S v ≠ 0) :
      D⁻¹ + -B ^ 2 * R v ^ 2 * (D * S v)⁻¹ = (1 - 2 * (R v ^ 2 * (B * S v)⁻¹)) * D⁻¹ := by
    field_simp [b0, hs, d0]
    linear_combination -(R v ^ 2) * hB
  have S0 (v : ℂ) (h : 1 + v ∈ Complex.slitPlane) : S v ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h))
  rw [eqW _ (S0 _ hv)] at hw w0
  change 1 + (D⁻¹ + -B ^ 2 * R u ^ 2 * (D * S u)⁻¹) ^ 2 ∈ Complex.slitPlane at hz
  rw [eqZ _ (S0 _ hv)] at hz
  have d := hasDerivAt_quadratic_cube_root_arctan_log (InterpretationLaws.complex_away_from_log_cut E)
    (ArctanDerivativeLaws.complex_away_from_log_cut E) (u := u) (J := J) hB hD (.inl hu) (.inl hv)
    Complex.log Complex.log q0 j0 (Complex.hasDerivAt_log hJ) w0 (Complex.hasDerivAt_log hw) hz
  refine d.congr_of_eventuallyEq ?_
  have dh : ∀ᶠ v in 𝓝 u, 1 + v ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds hv)
  filter_upwards [dh] with v hv
  change D * (complexAwayFromLogCut E).arctan _ + 2⁻¹ * Complex.log _ - (3 * 2⁻¹) * Complex.log _ =
    D * (complexAwayFromLogCut E).arctan _ + 2⁻¹ * Complex.log _ - (3 * 2⁻¹) * Complex.log _
  rw [eqZ _ (S0 _ hv), eqW _ (S0 _ hv)]
  rfl

/-- The logarithm argument and the arctangent cut test of the normalized primitive vary near a source point. -/
theorem quadratic_cube_root_complex_cuts_vary {t B D k z : ℂ} (hB : B ^ 3 = 2) (D0 : D ≠ 0) (k0 : k ≠ 0)
    (hR : ∀ᶠ v in 𝓝 t, 1 - (z + k * v) ∈ Complex.slitPlane)
    (hS : ∀ᶠ v in 𝓝 t, 1 + (z + k * v) ∈ Complex.slitPlane) :
    let U (v : ℂ) := z + k * v
    let R (v : ℂ) := (1 - U v) ^ (1 * 3⁻¹ : ℂ)
    let S (v : ℂ) := (1 + U v) ^ (1 * 3⁻¹ : ℂ)
    let Y (v : ℂ) := R v ^ 2 * (B * S v)⁻¹
    let Z (v : ℂ) := (1 - 2 * Y v) * D⁻¹
    HasNonzeroDerivativeNear t (fun v => R v ^ 2 + B * S v) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + Z v ^ 2) := by
  let U (v : ℂ) := z + k * v
  let R (v : ℂ) := (1 - U v) ^ (1 * 3⁻¹ : ℂ)
  let S (v : ℂ) := (1 + U v) ^ (1 * 3⁻¹ : ℂ)
  let Y (v : ℂ) := R v ^ 2 * (B * S v)⁻¹
  let Z (v : ℂ) := (1 - 2 * Y v) * D⁻¹
  let r' (v : ℂ) := 3⁻¹ * R v * (1 - U v)⁻¹ * -k
  let s' (v : ℂ) := 3⁻¹ * S v * (1 + U v)⁻¹ * k
  let w' (v : ℂ) := 2 * R v * r' v + B * s' v
  let y' (v : ℂ) := -(Y v * (3 + U v) * (3 * ((1 - U v) * (1 + U v)))⁻¹ * k)
  have b0 : B ≠ 0 := by intro h; norm_num [h] at hB
  have dU (v : ℂ) : HasDerivAt U k v := by simpa [U] using ((hasDerivAt_id' v).const_mul k).const_add z
  have derivs : ∀ᶠ v in 𝓝 t, R v ^ 3 = 1 - U v ∧ S v ^ 3 = 1 + U v ∧ R v ≠ 0 ∧ S v ≠ 0 ∧
      HasDerivAt R (r' v) v ∧ HasDerivAt S (s' v) v := by
    filter_upwards [hR, hS] with v hv hw
    obtain ⟨hr1, hr2, hr3⟩ := complex_third_power_and_derivative ((dU v).const_sub 1) hv
    obtain ⟨hs1, hs2, hs3⟩ := complex_third_power_and_derivative ((dU v).const_add 1) hw
    simpa only [R, S, r', s', one_mul] using And.intro hr1 ⟨hs1, hr2, hs2, hr3, hs3⟩
  have hY : ∀ᶠ v in 𝓝 t, HasDerivAt Y (y' v) v := by
    filter_upwards [derivs,hR,hS] with v ⟨_, _, r0, s0, dr, ds⟩ hv hw
    have d := (dr.fun_pow 2).mul ((ds.const_mul B).inv (mul_ne_zero b0 s0))
    have h1 : 1 - U v ≠ 0 := Complex.slitPlane_ne_zero hv
    have h2 : 1 + U v ≠ 0 := Complex.slitPlane_ne_zero hw
    refine d.congr_deriv ?_
    dsimp only [r', s', y', Y, Pi.inv_apply]
    push_cast
    field_simp [b0, r0, s0, h1, h2]
    ring
  have hW : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => R v ^ 2 + B * S v) (w' v) v := by
    filter_upwards [derivs] with v hv
    change HasDerivAt ((fun v => R v ^ 2) + (fun v => B * S v)) (w' v) v
    simpa only [w', Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hv.2.2.2.2.1.fun_pow 2).add (hv.2.2.2.2.2.const_mul B)
  refine ⟨⟨w', ?_⟩, ?_⟩
  · have near : ∀ᶠ v in 𝓝[≠] t, 1 - U v - 4 * (1 + U v) ^ 2 ≠ 0 := by
      refine (eventually_ne_zero_quadratic (-3 - 9 * z - 4 * z ^ 2) (-9 * k - 8 * z * k)
        (c := -4 * k ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ k0)) t).mono ?_
      intro v hv
      convert hv using 1
      dsimp only [U]; ring
    filter_upwards [nhdsWithin_le_nhds hW, nhdsWithin_le_nhds derivs, nhdsWithin_le_nhds hR,
      nhdsWithin_le_nhds hS, near] with v dw ⟨r3, s3, _, _, _, _⟩ hvr hvs hn
    refine ⟨dw, fun h0 => hn ?_⟩
    have h1 : 1 - U v ≠ 0 := Complex.slitPlane_ne_zero hvr
    have h2 : 1 + U v ≠ 0 := Complex.slitPlane_ne_zero hvs
    have eq : 2 * R v ^ 2 * (1 + U v) = B * S v * (1 - U v) := by
      dsimp only [w', r', s'] at h0
      apply (mul_right_cancel₀ k0)
      field_simp [h1, h2] at h0
      linear_combination -h0
    have e3 := congrArg (fun w : ℂ => w ^ 3) eq
    simp only [mul_pow, show ((2 : ℂ) ^ 3) = 8 by norm_num, hB, s3,
      show ∀ w : ℂ, (w ^ 2) ^ 3 = (w ^ 3) ^ 2 by intro; ring, r3] at e3
    apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h2) (pow_ne_zero 2 h1)))
    linear_combination -e3
  · have dz : ∀ᶠ v in 𝓝 t, HasDerivAt Z (-(2 * y' v) * D⁻¹) v := hY.mono fun _ hv =>
      ((hv.const_mul 2).const_sub 1).mul_const D⁻¹
    refine hasNonzeroDerivativeNear_one_add_sq ⟨fun v => -(2 * y' v) * D⁻¹, ?_⟩
      (dz.mono fun _ hv => hv.differentiableAt)
    filter_upwards [nhdsWithin_le_nhds dz, nhdsWithin_le_nhds derivs, nhdsWithin_le_nhds hR, nhdsWithin_le_nhds hS,
      eventually_ne_zero_linear (3 + z) k0 t] with v hd ⟨_, _, r0, s0, _, _⟩ hv hw hn
    refine ⟨hd, ?_⟩
    have n : 3 + U v ≠ 0 := by simpa [U, add_assoc] using hn
    have nY : Y v ≠ 0 := mul_ne_zero (pow_ne_zero _ r0) (inv_ne_zero (mul_ne_zero b0 s0))
    have nd := mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (mul_ne_zero (Complex.slitPlane_ne_zero hv) (Complex.slitPlane_ne_zero hw))
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero nY n) (inv_ne_zero nd)) k0)))) (inv_ne_zero D0)

/-- The printed quadratic `-3 - u²` approaches the negative real cut from below
along the ray `u = (1 + I) s`, so its logarithm is not continuous at zero. -/
theorem not_continuousAt_log_negative_three_sub_sq :
    ¬ ContinuousAt (fun u : ℂ => Complex.log (-3 - u ^ 2)) 0 := by
  let Q (s : ℝ) : ℂ := -3 + 2 * Complex.I * (s : ℂ) ^ 2
  let U (s : ℝ) : ℂ := (1 + Complex.I) * (s : ℂ)
  let f := 𝓝[>] (0 : ℝ)
  have hu : Tendsto U f (𝓝 0) := by
    have ht : ContinuousAt U 0 := by dsimp only [U]; fun_prop
    simpa [U] using ht.tendsto.mono_left (show f ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hQre : (-3 : ℂ).re < 0 := by norm_num
  have hQim : (-3 : ℂ).im = 0 := by norm_num
  have him (s : ℝ) : (Q s).im = 2 * s ^ 2 := by
    simp [Q, Complex.mul_im, Complex.mul_re, pow_two]
  have hq : Tendsto Q f (𝓝[{z : ℂ | 0 ≤ z.im}] (-3)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => ?_⟩
    · have ht : ContinuousAt Q 0 := by dsimp only [Q]; fun_prop
      simpa [Q] using ht.tendsto.mono_left (show f ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · change 0 ≤ (Q s).im
      rw [him]; positivity
  have hlog := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hQre hQim).tendsto.comp hq
  have hconj := (Complex.continuous_conj.tendsto (Complex.log (-3))).comp hlog
  intro h
  have hprint := h.tendsto.comp hu
  have heq : (fun s : ℝ => Complex.log (-3 - U s ^ 2)) =ᶠ[f]
      (fun s : ℝ => (starRingEnd ℂ) (Complex.log (Q s))) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hs
    have e : -3 - U s ^ 2 = (starRingEnd ℂ) (Q s) := by
      simp only [U, Q, map_add, map_mul, map_pow, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      linear_combination -(s : ℂ) ^ 2 * Complex.I_sq
    rw [e, Complex.log_conj]
    intro hc
    have hs : 0 < s := hs
    exact (show (Q s).im ≠ 0 by rw [him]; exact (by positivity : 0 < 2 * s ^ 2).ne') (Complex.arg_eq_pi_iff.1 hc).2
  have hlim : Complex.log (-3) = (starRingEnd ℂ) (Complex.log (-3)) :=
    tendsto_nhds_unique ((by simpa [Function.comp_def] using hprint : Tendsto (fun s => Complex.log (-3 - U s ^ 2)) f (𝓝 (Complex.log (-3)))).congr' heq) hconj
  have himlim := congrArg Complex.im hlim
  rw [Complex.conj_im, Complex.log_im, Complex.arg_eq_pi_iff.2 ⟨hQre, hQim⟩] at himlim
  linarith [Real.pi_pos]

end OSR.Toolkit
