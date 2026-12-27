module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticScaledArcsine
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Complex exterior elliptic forms for a rational quartic

The normalization is `y = (q x)²`, with factors `R = y - 1` and `S = y + 1`.
The principal roots of `R`, `S` and the quartic are kept separate.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Filter Topology

/-- In the plus-sign family, the normalized amplitude and both elliptic radicands
are off their cuts whenever `y` is nonreal. -/
theorem exterior_rational_plus_cuts {y : ℂ} (hy : y.im ≠ 0) :
    y - 1 ∈ Complex.slitPlane ∧ y + 1 ∈ Complex.slitPlane ∧
      -(y + 1) / (y - 1) ∈ Complex.slitPlane ∧ -1 / (y - 1) ∈ Complex.slitPlane ∧
      0 < (-(y + 1) / (y - 1)).im * (-1 / (y - 1)).im := by
  have hU : (-(y + 1) / (y - 1)).im = 2 * y.im / Complex.normSq (y - 1) := by
    simp [Complex.div_im, Complex.mul_im, Complex.mul_re]
    ring
  have hV : (-1 / (y - 1)).im = y.im / Complex.normSq (y - 1) := by
    simp [Complex.div_im, Complex.mul_im, Complex.mul_re, neg_div]
  have hnorm : 0 < Complex.normSq (y - 1) := by
    apply Complex.normSq_pos.mpr
    intro h
    apply hy
    simpa using congrArg Complex.im h
  refine ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hy)),
    Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using hy)),
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hU]; exact div_ne_zero (mul_ne_zero (by norm_num) hy) hnorm.ne')),
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hV]; exact div_ne_zero hy hnorm.ne')), ?_⟩
  rw [hU, hV, show 2 * y.im / Complex.normSq (y - 1) * (y.im / Complex.normSq (y - 1)) =
    2 * (y.im / Complex.normSq (y - 1)) ^ 2 by ring]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (div_ne_zero hy hnorm.ne'))

/-- When the plus-sign integrand is defined, no point of either axis survives
both the amplitude-root cut and the arcsine cut. -/
theorem exterior_rational_plus_cuts_exact {y : ℂ} :
    (y - 1 ∈ Complex.slitPlane ∧ -(y + 1) / (y - 1) ∈ Complex.slitPlane) ↔ y.im ≠ 0 := by
  refine ⟨?_, fun hy => ⟨(exterior_rational_plus_cuts hy).1, (exterior_rational_plus_cuts hy).2.2.1⟩⟩
  rintro ⟨hR, hU⟩ hz
  rw [show y = (y.re : ℂ) from Complex.ext (by simp) (by simpa using hz)] at hR hU
  norm_cast at hR hU
  have hr : 1 < y.re := by
    rw [Complex.ofReal_mem_slitPlane] at hR
    linarith
  rw [Complex.ofReal_mem_slitPlane] at hU
  exact (div_neg_of_neg_of_pos (by linarith : -(y.re + 1) < 0) (by linarith : 0 < y.re - 1)).not_gt hU

/-- Derivatives of the two printed elliptic products for the plus-sign amplitude. -/
theorem hasDerivAt_elliptic_exterior_rational_plus {C q t : ℂ} (hC : C ≠ 0)
    (hy : ((q * t) ^ 2).im ≠ 0) (hA : C * ((q * t) ^ 2 - 1) * ((q * t) ^ 2 + 1) ∈ Complex.slitPlane) :
    let R := fun x : ℂ => (q * x) ^ 2 - 1
    let S := fun x : ℂ => (q * x) ^ 2 + 1
    let A := fun x : ℂ => C * R x * S x
    let K := fun x : ℂ => ComplexFunctions.sqrt (R x) * ComplexFunctions.sqrt (S x) /
      ComplexFunctions.sqrt (A x)
    let w := fun x : ℂ => ComplexFunctions.sqrt 2 * q * x / ComplexFunctions.sqrt (R x)
    let φ := fun x : ℂ => ComplexFunctions.arcsin (w x)
    (∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin (w x)) ∧
    (∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (φ x) (2 : ℂ)⁻¹) ∧
    HasDerivAt (fun x => K x * complexEllipticF (φ x) (2 : ℂ)⁻¹)
      (ComplexFunctions.sqrt 2 * q / ComplexFunctions.sqrt (A t)) t ∧
    HasDerivAt (fun x => K x * complexEllipticE (φ x) (2 : ℂ)⁻¹)
      (ComplexFunctions.sqrt 2 * q * (-1 / R t) / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let R := fun x : ℂ => (q * x) ^ 2 - 1
  let S := fun x : ℂ => (q * x) ^ 2 + 1
  let A := fun x : ℂ => C * R x * S x
  let K := fun x : ℂ => ComplexFunctions.sqrt (R x) * ComplexFunctions.sqrt (S x) /
    ComplexFunctions.sqrt (A x)
  let k := ComplexFunctions.sqrt 2 * q
  let w := fun x : ℂ => k * x / ComplexFunctions.sqrt (R x)
  let U := fun x : ℂ => -S x / R x
  let V := fun x : ℂ => -1 / R x
  obtain ⟨hR, hS, hU, hV, hUV⟩ := exterior_rational_plus_cuts hy
  change R t ∈ Complex.slitPlane at hR
  change S t ∈ Complex.slitPlane at hS
  change A t ∈ Complex.slitPlane at hA
  change U t ∈ Complex.slitPlane at hU
  change V t ∈ Complex.slitPlane at hV
  change 0 < (U t).im * (V t).im at hUV
  have r0 := Complex.slitPlane_ne_zero hR
  have sr := sqrt_ne_zero_of_mem_slitPlane hR
  have sa := sqrt_ne_zero_of_mem_slitPlane hA
  have su := sqrt_ne_zero_of_mem_slitPlane hU
  have sv := sqrt_ne_zero_of_mem_slitPlane hV
  have cR : ContinuousAt R t := by fun_prop
  have cS : ContinuousAt S t := by fun_prop
  have cA : ContinuousAt A t := by fun_prop
  have cs (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt ComplexFunctions.sqrt z := continuousAt_cpow_const hz
  have cK : ContinuousAt K t := (((cs _ hR).comp cR).mul ((cs _ hS).comp cS)).div ((cs _ hA).comp cA) sa
  have hsq : ∀ᶠ x in 𝓝 t, K x ^ 2 = C⁻¹ := by
    filter_upwards [cR.eventually_ne r0, cS.eventually_ne (Complex.slitPlane_ne_zero hS)] with x hx hy
    dsimp only [K]
    simp only [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq, A]
    field_simp [hC, hx, hy]
  have dK := (hasDerivAt_const t (K t)).congr_of_eventuallyEq (eventually_const_of_sq cK (inv_ne_zero hC) hsq)
  have dt := hasDerivAt_id' t
  have dR : HasDerivAt R (2 * q ^ 2 * t) t := by
    refine (((dt.const_mul q).fun_pow 2).sub_const 1).congr_deriv ?_
    simp
    ring
  have dS := dR.cpow_const (c := (2 : ℂ)⁻¹) hR
  have dw : HasDerivAt w (-k / (R t * ComplexFunctions.sqrt (R t))) t := by
    refine ((dt.const_mul k).div dS sr).congr_deriv ?_
    rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
    let s := ComplexFunctions.sqrt (R t)
    change (k * 1 * s - k * t * ((2 : ℂ)⁻¹ * s⁻¹ * (2 * q ^ 2 * t))) / s ^ 2 = -k / (R t * s)
    field_simp [show s ≠ 0 from sr, r0]
    rw [show s ^ 2 = R t from SymbolicDerivative.FnC.sqrt_sq _]
    dsimp only [R]
    ring
  have hk : k ^ 2 = 2 * q ^ 2 := by dsimp [k]; rw [mul_pow, SymbolicDerivative.FnC.sqrt_sq]
  have hrad (x : ℂ) (hx : R x ≠ 0) : 1 - w x ^ 2 = U x ∧ 1 - (2 : ℂ)⁻¹ * w x ^ 2 = V x := by
    dsimp only [w, U, V]
    rw [div_pow, mul_pow, hk, SymbolicDerivative.FnC.sqrt_sq]
    constructor <;> field_simp [hx] <;> dsimp [R, S] <;> ring
  have nh : ∀ᶠ x in 𝓝 t, ((q * x) ^ 2).im ≠ 0 :=
    (show ContinuousAt (fun x : ℂ => ((q * x) ^ 2).im) t by fun_prop).eventually_ne hy
  let I := FieldInterpretation.complex.withHeadInterpretation .none
  have cut {z : ℂ} (hz : z ∈ Complex.slitPlane) : SquareRootDefinedAndNonzero I z :=
    ⟨⟨intValue?_two_complex, Or.inl hz⟩, Complex.slitPlane_ne_zero hz⟩
  have h₁ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - w x ^ 2) := nh.mono fun x hx => by
    obtain ⟨hr, _, hu, _, _⟩ := exterior_rational_plus_cuts hx
    rw [(hrad x (Complex.slitPlane_ne_zero hr)).1]
    exact cut hu
  have h₂ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (2 : ℂ)⁻¹ * w x ^ 2) := nh.mono fun x hx => by
    obtain ⟨hr, _, _, hv, _⟩ := exterior_rational_plus_cuts hx
    rw [(hrad x (Complex.slitPlane_ne_zero hr)).2]
    exact cut hv
  let L := EllipticIntegralDerivativeLaws.complex .none
  have dF := L.hasDerivAt_ellipticF_of_arcsin h₁ h₂ dw
  have dE := L.hasDerivAt_ellipticE_of_arcsin h₁ h₂ dw
  have hs : ComplexFunctions.sqrt (S t) = ComplexFunctions.sqrt (U t) / ComplexFunctions.sqrt (V t) := by
    rw [← complex_sqrt_div_of_same_im_sign hUV]
    congr 1
    dsimp [U, V]
    field_simp [r0]
  refine ⟨dF.1, dF.2.1, (dK.fun_mul dF.2.2).congr_deriv ?_, (dK.fun_mul dE.2.2).congr_deriv ?_⟩
  · simp only [zero_mul, zero_add]
    change K t * ((ComplexFunctions.sqrt (1 - (2 : ℂ)⁻¹ * w t ^ 2))⁻¹ *
      ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (-k / (R t * ComplexFunctions.sqrt (R t))))) =
        k / ComplexFunctions.sqrt (A t)
    rw [(hrad t r0).1, (hrad t r0).2]
    dsimp only [K]
    rw [hs]
    field_simp [r0, sr, su, sv, sa]
    rw [SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [V]
    field_simp [r0]
  · simp only [zero_mul, zero_add]
    change K t * (ComplexFunctions.sqrt (1 - (2 : ℂ)⁻¹ * w t ^ 2) *
      ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (-k / (R t * ComplexFunctions.sqrt (R t))))) =
        k * (-1 / R t) / ComplexFunctions.sqrt (A t)
    rw [(hrad t r0).1, (hrad t r0).2]
    dsimp only [K]
    rw [hs]
    field_simp [r0, sr, su, sv, sa]

/-- Adding the rational term gives the two normalized rational quartic integrands. -/
theorem hasDerivAt_exterior_rational_plus_primitives {C q t : ℂ} (hC : C ≠ 0) (hq : q ≠ 0)
    (hy : ((q * t) ^ 2).im ≠ 0) (hA : C * ((q * t) ^ 2 - 1) * ((q * t) ^ 2 + 1) ∈ Complex.slitPlane) :
    let Y := fun x : ℂ => (q * x) ^ 2
    let R := fun x : ℂ => Y x - 1
    let S := fun x : ℂ => Y x + 1
    let A := fun x : ℂ => C * R x * S x
    let k := ComplexFunctions.sqrt 2 * q
    let K := fun x : ℂ => ComplexFunctions.sqrt (R x) * ComplexFunctions.sqrt (S x) /
      ComplexFunctions.sqrt (A x)
    let φ := fun x : ℂ => ComplexFunctions.arcsin (k * x / ComplexFunctions.sqrt (R x))
    let F := fun x : ℂ => K x * complexEllipticF (φ x) (2 : ℂ)⁻¹
    let E := fun x : ℂ => K x * complexEllipticE (φ x) (2 : ℂ)⁻¹
    let T := fun x : ℂ => x / ComplexFunctions.sqrt (A x)
    HasDerivAt (fun x => T x - E x / k + F x / k) (1 / (S t * ComplexFunctions.sqrt (A t))) t ∧
    HasDerivAt (fun x => -T x + E x / k) (Y t / (S t * ComplexFunctions.sqrt (A t))) t := by
  dsimp only
  let Y := fun x : ℂ => (q * x) ^ 2
  let R := fun x : ℂ => Y x - 1
  let S := fun x : ℂ => Y x + 1
  let A := fun x : ℂ => C * R x * S x
  let k := ComplexFunctions.sqrt 2 * q
  change A t ∈ Complex.slitPlane at hA
  have s0 := sqrt_ne_zero_of_mem_slitPlane hA
  obtain ⟨hR, hS, _, _, _⟩ := exterior_rational_plus_cuts hy
  have r0 : R t ≠ 0 := Complex.slitPlane_ne_zero hR
  have u0 : S t ≠ 0 := Complex.slitPlane_ne_zero hS
  have k0 : k ≠ 0 := mul_ne_zero (sqrt_ne_zero_of_mem_slitPlane (Or.inl (by norm_num))) hq
  have dt := hasDerivAt_id' t
  have dA : HasDerivAt A (4 * C * q ^ 4 * t ^ 3) t := by
    have h : A = fun x => C * q ^ 4 * x ^ 4 - C := by funext x; dsimp [A, R, S, Y]; ring
    rw [h]
    refine (((dt.fun_pow 4).const_mul (C * q ^ 4)).sub_const C).congr_deriv ?_
    simp
    ring
  have dT : HasDerivAt (fun x => x / ComplexFunctions.sqrt (A x))
      (-(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t))) t := by
    refine (dt.div (dA.cpow_const (c := (2 : ℂ)⁻¹) hA) s0).congr_deriv ?_
    rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
    change (1 * ComplexFunctions.sqrt (A t) - t * ((2 : ℂ)⁻¹ * (ComplexFunctions.sqrt (A t))⁻¹ * (4 * C * q ^ 4 * t ^ 3))) /
      (ComplexFunctions.sqrt (A t)) ^ 2 = _
    have hs := SymbolicDerivative.FnC.sqrt_sq (A t)
    generalize hs' : ComplexFunctions.sqrt (A t) = s at s0 hs ⊢
    change (1 * s - t * ((2 : ℂ)⁻¹ * s⁻¹ * (4 * C * q ^ 4 * t ^ 3))) / s ^ 2 = _
    field_simp [show s ≠ 0 from s0, r0, u0]
    simp only [pow_succ _ 2, hs]
    dsimp only [A, R, S, Y]
    ring
  obtain ⟨_, _, dF, dE⟩ := hasDerivAt_elliptic_exterior_rational_plus hC hy hA
  refine ⟨((dT.sub (dE.div_const k)).add (dF.div_const k)).congr_deriv ?_,
    (dT.neg.add (dE.div_const k)).congr_deriv ?_⟩
  · change -(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t)) -
      (k * (-1 / R t) / ComplexFunctions.sqrt (A t)) / k +
      (k / ComplexFunctions.sqrt (A t)) / k = 1 / (S t * ComplexFunctions.sqrt (A t))
    field_simp [r0, u0, s0, k0]
    dsimp only [R, S]
    ring
  · change -(-(Y t ^ 2 + 1) / (R t * S t * ComplexFunctions.sqrt (A t))) +
      (k * (-1 / R t) / ComplexFunctions.sqrt (A t)) / k =
      Y t / (S t * ComplexFunctions.sqrt (A t))
    field_simp [r0, u0, s0, k0]
    dsimp only [R, S]
    ring

/-- Interpret the positive ratio `e/d` and normalize the quartic without splitting its root. -/
theorem exterior_rational_plus_coefficients (E : HeadInterpretation ℂ) {a c d e : ℂ}
    (hd : d ≠ 0) (hrel : c * d ^ 2 + a * e ^ 2 = 0)
    (hp : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (e * d⁻¹)) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let p := e * d⁻¹
    let q := I.root p 2
    I.rootDefined p 2 ∧ q ≠ 0 ∧ q ^ 2 = p ∧
      (∀ x : ℂ, ((q * x) ^ 2).im ≠ 0 ↔ (x ^ 2).im ≠ 0) ∧
      (∀ x : ℂ, a + c * x ^ 4 = -a * ((q * x) ^ 2 - 1) * ((q * x) ^ 2 + 1)) ∧
      (∀ x : ℂ, d + e * x ^ 2 = d * ((q * x) ^ 2 + 1)) := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let p := e * d⁻¹
  let q := I.root p 2
  let L := EllipticRadicandLaws.complex E
  obtain ⟨hP, hp0⟩ := L.pos p hp
  have hq2 := L.sq p hP
  have him : p.im = 0 := hp.2.1
  have hre : 0 < p.re := hp.2.2
  have hc : c = -a * p ^ 2 := by
    dsimp only [p]
    field_simp [hd]
    linear_combination hrel
  refine ⟨hP, L.root_ne_zero hP hp0, hq2, ?_, ?_, ?_⟩
  · intro x
    rw [mul_pow, hq2, Complex.mul_im, him, zero_mul, add_zero]
    exact mul_ne_zero_iff_left hre.ne'
  · intro x
    rw [mul_pow, hq2, hc]
    ring
  · intro x
    rw [mul_pow, hq2]
    dsimp only [p]
    field_simp [hd]
    ring

end OSR.Toolkit
