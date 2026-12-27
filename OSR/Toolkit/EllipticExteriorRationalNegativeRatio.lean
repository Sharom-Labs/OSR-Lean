module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticExteriorRationalQuartic
import OSR.Toolkit.EllipticScaledArcsine
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Exterior rational quartics with negative quadratic ratio

On writing the ratio as `-q²`, the printed amplitude has square `2/(1+(q x)²)`.
The positive real axis is admitted wherever the integrand is defined.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Filter Topology

/-- The cut of `y` is the only extra cut for the negative-ratio amplitude. -/
theorem exterior_rational_negative_ratio_cuts {C : ℝ} {y : ℂ} (hC : 0 < C)
    (hA : (C : ℂ) * (y - 1) * (y + 1) ∈ Complex.slitPlane) (hy : y ∈ Complex.slitPlane) :
    y - 1 ∈ Complex.slitPlane ∧ y + 1 ∈ Complex.slitPlane ∧
      (y - 1) / (y + 1) ∈ Complex.slitPlane ∧ y / (y + 1) ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt ((y - 1) / (y + 1)) =
        ComplexFunctions.sqrt (y - 1) / ComplexFunctions.sqrt (y + 1) ∧
      ComplexFunctions.sqrt (y / (y + 1)) = ComplexFunctions.sqrt y / ComplexFunctions.sqrt (y + 1) := by
  by_cases hz : y.im = 0
  · have he : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using hz)
    rw [he] at hy hA ⊢
    norm_cast at hA hy ⊢
    rw [Complex.ofReal_mem_slitPlane] at hA hy
    have hs : 0 < y.re + 1 := by linarith
    have hr : 0 < y.re - 1 := pos_of_mul_pos_right (pos_of_mul_pos_left hA hs.le) hC.le
    refine ⟨Complex.ofReal_mem_slitPlane.2 hr, Complex.ofReal_mem_slitPlane.2 hs,
      Complex.ofReal_mem_slitPlane.2 (div_pos hr hs), Complex.ofReal_mem_slitPlane.2 (div_pos hy hs), ?_, ?_⟩
    · have zz := complex_sqrt_ofReal (div_nonneg hr.le hs.le)
      rw [zz, complex_sqrt_ofReal hr.le, complex_sqrt_ofReal hs.le, Real.sqrt_div hr.le]
      push_cast
      rfl
    · have zz := complex_sqrt_ofReal (div_nonneg hy.le hs.le)
      rw [zz, complex_sqrt_ofReal hy.le, complex_sqrt_ofReal hs.le, Real.sqrt_div hy.le]
      push_cast
      rfl
  · have hnorm : 0 < Complex.normSq (y + 1) := by
      apply Complex.normSq_pos.mpr
      intro h
      apply hz
      simpa using congrArg Complex.im h
    have hU : ((y - 1) / (y + 1)).im = 2 * y.im / Complex.normSq (y + 1) := by
      simp [Complex.div_im, Complex.mul_im, Complex.mul_re]
      ring
    have hV : (y / (y + 1)).im = y.im / Complex.normSq (y + 1) := by
      simp [Complex.div_im, Complex.mul_im, Complex.mul_re]
      ring
    refine ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hz)),
      Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hz)),
      Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hU]; exact div_ne_zero (mul_ne_zero (by norm_num) hz) hnorm.ne')),
      Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hV]; exact div_ne_zero hz hnorm.ne')), ?_, ?_⟩
    · apply complex_sqrt_div_of_same_im_sign
      simpa only [Complex.sub_im, Complex.add_im, Complex.one_im, sub_zero, add_zero, ← pow_two] using sq_pos_of_ne_zero hz
    · apply complex_sqrt_div_of_same_im_sign
      simpa only [Complex.add_im, Complex.one_im, add_zero, ← pow_two] using sq_pos_of_ne_zero hz

/-- Differentiating the amplitude through its square avoids splitting the quartic root. -/
theorem hasDerivAt_elliptic_exterior_rational_negative_ratio {C : ℝ} {q t : ℂ} (hC : 0 < C) (hq : q ≠ 0)
    (hy : (q * t) ^ 2 ∈ Complex.slitPlane)
    (hA : (C : ℂ) * ((q * t) ^ 2 - 1) * ((q * t) ^ 2 + 1) ∈ Complex.slitPlane) :
    let Y := fun x : ℂ => (q * x) ^ 2
    let R := fun x : ℂ => Y x - 1
    let S := fun x : ℂ => Y x + 1
    let A := fun x : ℂ => (C : ℂ) * R x * S x
    let k := ComplexFunctions.sqrt (2 * (C : ℂ))
    let K := fun x : ℂ => x / (ComplexFunctions.sqrt (Y x) * k)
    let w := fun x : ℂ => k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt (A x)
    let φ := fun x : ℂ => ComplexFunctions.arcsin (w x)
    (∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin (w x)) ∧
    (∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (φ x) (2 : ℂ)⁻¹) ∧
    HasDerivAt (fun x => K x * complexEllipticF (φ x) (2 : ℂ)⁻¹)
      (-(ComplexFunctions.sqrt (A t))⁻¹) t ∧
    HasDerivAt (fun x => K x * complexEllipticE (φ x) (2 : ℂ)⁻¹)
      (-(Y t / S t) / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => (C : ℂ) * R x * S x
  let k := ComplexFunctions.sqrt (2 * (C : ℂ))
  let K := fun x : ℂ => x / (ComplexFunctions.sqrt (Y x) * k)
  let w := fun x : ℂ => k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt (A x)
  change A t ∈ Complex.slitPlane at hA
  change Y t ∈ Complex.slitPlane at hy
  obtain ⟨hR, hS, hU, hV, hu, hv⟩ := exterior_rational_negative_ratio_cuts hC hA hy
  change R t ∈ Complex.slitPlane at hR
  change S t ∈ Complex.slitPlane at hS
  change ComplexFunctions.sqrt (R t / S t) = ComplexFunctions.sqrt (R t) / ComplexFunctions.sqrt (S t) at hu
  change ComplexFunctions.sqrt (Y t / S t) = ComplexFunctions.sqrt (Y t) / ComplexFunctions.sqrt (S t) at hv
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hkA : 2 * (C : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.mul_re]; positivity)
  have k0 : k ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hkA
  have k2 : k ^ 2 = 2 * (C : ℂ) := SymbolicDerivative.FnC.sqrt_sq _
  have sy := sqrt_ne_zero_of_mem_slitPlane hy
  have sr := sqrt_ne_zero_of_mem_slitPlane hR
  have ss := sqrt_ne_zero_of_mem_slitPlane hS
  have sa := sqrt_ne_zero_of_mem_slitPlane hA
  have s0 := Complex.slitPlane_ne_zero hS
  have t0 : t ≠ 0 := fun h => Complex.slitPlane_ne_zero hy (by simp [Y, h])
  have dt := hasDerivAt_id' t
  have dY : HasDerivAt Y (2 * q ^ 2 * t) t := by
    refine ((dt.const_mul q).fun_pow 2).congr_deriv ?_
    simp
    ring
  have dR := dY.sub_const 1
  have dS := dY.add_const 1
  have dA : HasDerivAt A (4 * (C : ℂ) * q ^ 4 * t ^ 3) t := by
    have h : A = fun x => (C : ℂ) * q ^ 4 * x ^ 4 - C := by funext x; dsimp [A, R, S, Y]; ring
    rw [h]
    refine (((dt.fun_pow 4).const_mul ((C : ℂ) * q ^ 4)).sub_const (C : ℂ)).congr_deriv ?_
    simp
    ring
  have near := (dY.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hy)).and
    (dA.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hA))
  have w_sq : ∀ᶠ x in 𝓝 t, w x ^ 2 = 2 / S x := near.mono fun x hx => by
    obtain ⟨hr, hs, _, _, _, _⟩ := exterior_rational_negative_ratio_cuts hC hx.2 hx.1
    dsimp only [w]
    rw [div_pow, mul_pow, k2, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [A]
    field_simp [hC0, show R x ≠ 0 from Complex.slitPlane_ne_zero hr, show S x ≠ 0 from Complex.slitPlane_ne_zero hs]
  have w0 : w t ≠ 0 := div_ne_zero (mul_ne_zero k0 sr) sa
  have dw : HasDerivAt w (-(2 * q ^ 2 * t) / (S t ^ 2 * w t)) t := by
    have dw' := (((dR.cpow_const (c := (2 : ℂ)⁻¹) hR).const_mul k).div
      (dA.cpow_const (c := (2 : ℂ)⁻¹) hA) sa)
    have hs' := (((dS.inv s0).const_mul (2 : ℂ)).congr_of_eventuallyEq
      (w_sq.mono fun x hx => hx.trans (div_eq_mul_inv _ _)))
    have he := (dw'.fun_pow 2).unique hs'
    refine dw'.congr_deriv ?_
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) w0)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
    refine he.trans ?_
    field_simp [s0, w0]
    change -(S t ^ 2 / S t ^ 2) = -1
    rw [div_self (pow_ne_zero 2 s0)]
  have cK : ContinuousAt K t :=
    continuousAt_id.div (((show ContinuousAt ComplexFunctions.sqrt (Y t) from continuousAt_cpow_const hy).comp dY.continuousAt).mul_const k)
      (mul_ne_zero sy k0)
  have hK : ∀ᶠ x in 𝓝 t, K x ^ 2 = (q ^ 2 * (2 * (C : ℂ)))⁻¹ := by
    filter_upwards [continuousAt_id.eventually_ne t0] with x hx
    dsimp only [K]
    rw [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, k2]
    dsimp only [Y]
    rw [mul_pow]
    field_simp [hq, hx, hC0]
    exact div_self hx
  have dK := (hasDerivAt_const t (K t)).congr_of_eventuallyEq (eventually_const_of_sq cK
    (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) (mul_ne_zero (by norm_num) hC0))) hK)
  let I := FieldInterpretation.complex.withHeadInterpretation .none
  have cut {z : ℂ} (hz : z ∈ Complex.slitPlane) : SquareRootDefinedAndNonzero I z :=
    ⟨⟨intValue?_two_complex, Or.inl hz⟩, Complex.slitPlane_ne_zero hz⟩
  have hrad (x : ℂ) (hx : S x ≠ 0) (hw : w x ^ 2 = 2 / S x) :
      1 - w x ^ 2 = R x / S x ∧ 1 - (2 : ℂ)⁻¹ * w x ^ 2 = Y x / S x := by
    rw [hw]
    constructor <;> field_simp [hx] <;> dsimp only [R, S] <;> ring
  have h₁ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - w x ^ 2) := (near.and w_sq).mono fun x hx => by
    obtain ⟨_, hs, hu, _, _, _⟩ := exterior_rational_negative_ratio_cuts hC hx.1.2 hx.1.1
    rw [(hrad x (Complex.slitPlane_ne_zero hs) hx.2).1]
    exact cut hu
  have h₂ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (2 : ℂ)⁻¹ * w x ^ 2) := (near.and w_sq).mono fun x hx => by
    obtain ⟨_, hs, _, hv, _, _⟩ := exterior_rational_negative_ratio_cuts hC hx.1.2 hx.1.1
    rw [(hrad x (Complex.slitPlane_ne_zero hs) hx.2).2]
    exact cut hv
  let L := EllipticIntegralDerivativeLaws.complex .none
  have dF := L.hasDerivAt_ellipticF_of_arcsin h₁ h₂ dw
  have dE := L.hasDerivAt_ellipticE_of_arcsin h₁ h₂ dw
  refine ⟨dF.1, dF.2.1, (dK.fun_mul dF.2.2).congr_deriv ?_, (dK.fun_mul dE.2.2).congr_deriv ?_⟩
  · simp only [zero_mul, zero_add]
    change K t * ((ComplexFunctions.sqrt (1 - (2 : ℂ)⁻¹ * w t ^ 2))⁻¹ *
      ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (-(2 * q ^ 2 * t) / (S t ^ 2 * w t)))) =
        -(ComplexFunctions.sqrt (A t))⁻¹
    rw [(hrad t s0 w_sq.self_of_nhds).1, (hrad t s0 w_sq.self_of_nhds).2, hu, hv]
    dsimp only [K, w]
    field_simp [s0, sy, sr, ss, sa, k0, w0]
    simp only [k2, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [A, Y]
    ring
  · simp only [zero_mul, zero_add]
    change K t * (ComplexFunctions.sqrt (1 - (2 : ℂ)⁻¹ * w t ^ 2) *
      ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (-(2 * q ^ 2 * t) / (S t ^ 2 * w t)))) =
        -(Y t / S t) / ComplexFunctions.sqrt (A t)
    rw [(hrad t s0 w_sq.self_of_nhds).1, (hrad t s0 w_sq.self_of_nhds).2, hu, hv]
    dsimp only [K, w]
    field_simp [s0, sy, sr, ss, sa, k0, w0]
    simp only [k2, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [A, Y]
    ring

/-- Add the rational term to obtain the two printed negative-ratio primitives. -/
theorem hasDerivAt_exterior_rational_negative_ratio_primitives {C : ℝ} {q t : ℂ} (hC : 0 < C) (hq : q ≠ 0)
    (hy : (q * t) ^ 2 ∈ Complex.slitPlane)
    (hA : (C : ℂ) * ((q * t) ^ 2 - 1) * ((q * t) ^ 2 + 1) ∈ Complex.slitPlane) :
    let Y := fun x : ℂ => (q * x) ^ 2
    let R := fun x : ℂ => Y x - 1
    let S := fun x : ℂ => Y x + 1
    let A := fun x : ℂ => (C : ℂ) * R x * S x
    let k := ComplexFunctions.sqrt (2 * (C : ℂ))
    let K := fun x : ℂ => x / (ComplexFunctions.sqrt (Y x) * k)
    let φ := fun x : ℂ => ComplexFunctions.arcsin (k * ComplexFunctions.sqrt (R x) / ComplexFunctions.sqrt (A x))
    let F := fun x : ℂ => K x * complexEllipticF (φ x) (2 : ℂ)⁻¹
    let E := fun x : ℂ => K x * complexEllipticE (φ x) (2 : ℂ)⁻¹
    let T := fun x : ℂ => x / ComplexFunctions.sqrt (A x)
    HasDerivAt (fun x => T x - E x) (-(1 / (R t * ComplexFunctions.sqrt (A t)))) t ∧
    HasDerivAt (fun x => -T x + E x - F x) (Y t / (R t * ComplexFunctions.sqrt (A t))) t := by
  dsimp only
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => (C : ℂ) * R x * S x
  change A t ∈ Complex.slitPlane at hA
  have s0 := sqrt_ne_zero_of_mem_slitPlane hA
  obtain ⟨hR, hS, _, _, _, _⟩ := exterior_rational_negative_ratio_cuts hC hA hy
  have r0 : R t ≠ 0 := Complex.slitPlane_ne_zero hR
  have u0 : S t ≠ 0 := Complex.slitPlane_ne_zero hS
  have dt := hasDerivAt_id' t
  have dA : HasDerivAt A (4 * (C : ℂ) * q ^ 4 * t ^ 3) t := by
    have h : A = fun x => (C : ℂ) * q ^ 4 * x ^ 4 - C := by funext x; dsimp [A, R, S, Y]; ring
    rw [h]
    refine (((dt.fun_pow 4).const_mul ((C : ℂ) * q ^ 4)).sub_const (C : ℂ)).congr_deriv ?_
    simp
    ring
  have dT : HasDerivAt (fun x => x / ComplexFunctions.sqrt (A x))
      (-(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t))) t := by
    refine (dt.div (dA.cpow_const (c := (2 : ℂ)⁻¹) hA) s0).congr_deriv ?_
    rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
    change (1 * ComplexFunctions.sqrt (A t) - t * ((2 : ℂ)⁻¹ * (ComplexFunctions.sqrt (A t))⁻¹ *
        (4 * (C : ℂ) * q ^ 4 * t ^ 3))) / (ComplexFunctions.sqrt (A t)) ^ 2 = _
    have hs := SymbolicDerivative.FnC.sqrt_sq (A t)
    generalize ComplexFunctions.sqrt (A t) = s at s0 hs ⊢
    field_simp [s0, r0, u0]
    simp only [pow_succ _ 2, hs]
    dsimp only [A, R, S, Y]
    ring
  obtain ⟨_, _, dF, dE⟩ := hasDerivAt_elliptic_exterior_rational_negative_ratio hC hq hy hA
  refine ⟨(dT.sub dE).congr_deriv ?_, ((dT.neg.add dE).sub dF).congr_deriv ?_⟩
  · change -(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t)) -
      (-(Y t / S t) / ComplexFunctions.sqrt (A t)) = -(1 / (R t * ComplexFunctions.sqrt (A t)))
    field_simp [r0, u0, s0]
    dsimp only [R, S]
    ring
  · change -(-(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t))) +
      (-(Y t / S t) / ComplexFunctions.sqrt (A t)) - (-(ComplexFunctions.sqrt (A t))⁻¹) =
      Y t / (R t * ComplexFunctions.sqrt (A t))
    field_simp [r0, u0, s0]
    dsimp only [R, S]
    ring

/-- Normalize the negative-ratio quartic while preserving its one exact exclusion. -/
theorem exterior_rational_negative_ratio_coefficients (E : HeadInterpretation ℂ) {a c d e : ℂ}
    (ha : (FieldInterpretation.complex.withHeadInterpretation E).lt a 0)
    (hd : d ≠ 0) (hrel : c * d ^ 2 + a * e ^ 2 = 0)
    (hp : (FieldInterpretation.complex.withHeadInterpretation E).lt (e * d⁻¹) 0) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let p := -(e * d⁻¹)
    let q := I.root p 2
    let C := -a.re
    0 < C ∧ a = -(C : ℂ) ∧ I.rootDefined p 2 ∧ q ≠ 0 ∧ q ^ 2 = p ∧
      (∀ x : ℂ, (q * x) ^ 2 ∈ Complex.slitPlane ↔ x ^ 2 ∈ Complex.slitPlane) ∧
      (∀ x : ℂ, a + c * x ^ 4 = (C : ℂ) * ((q * x) ^ 2 - 1) * ((q * x) ^ 2 + 1)) ∧
      (∀ x : ℂ, d + e * x ^ 2 = -d * ((q * x) ^ 2 - 1)) := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let p := -(e * d⁻¹)
  let q := I.root p 2
  let C := -a.re
  have hC : 0 < C := neg_pos.mpr ha.2.2
  have ha' : a = -(C : ℂ) := Complex.ext (by simp [C]) (by simpa using ha.1)
  have hp' : I.lt 0 p := ⟨by simp, by change (-(e * d⁻¹)).im = 0; rw [Complex.neg_im, hp.1, neg_zero],
    by change 0 < (-(e * d⁻¹)).re; rw [Complex.neg_re]; exact neg_pos.mpr hp.2.2⟩
  have hrel' : c * d ^ 2 + a * (-e) ^ 2 = 0 := by simpa only [neg_sq] using hrel
  obtain ⟨hP, hq0, hq2, _, hA, _⟩ := exterior_rational_plus_coefficients E hd hrel'
    (by simpa only [neg_mul] using hp')
  simp only [neg_mul] at hP hq0 hq2 hA
  have hpr : 0 < p.re := hp'.2.2
  have hpi : p.im = 0 := hp'.2.1
  refine ⟨hC, ha', hP, hq0, hq2, ?_, ?_, ?_⟩
  · intro x
    rw [mul_pow, hq2]
    change p * x ^ 2 ∈ Complex.slitPlane ↔ _
    simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hpi, zero_mul, sub_zero, add_zero,
      mul_pos_iff_of_pos_left hpr, mul_ne_zero_iff_left hpr.ne']
  · intro x
    change a + c * x ^ 4 = (C : ℂ) * ((q * x) ^ 2 - 1) * ((q * x) ^ 2 + 1)
    rw [hA, ← neg_mul, ← neg_mul, show -a = (C : ℂ) from congrArg Neg.neg ha' |>.trans (neg_neg _)]
  · intro x
    rw [mul_pow, hq2]
    field_simp [hd]
    ring

end OSR.Toolkit
