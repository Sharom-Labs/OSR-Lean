module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.WithExt
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Scaled complex arcsine for a factored even quartic

The amplitude `x / √P(x)` with `P(x) = α + β x²` has arcsine radicand
`(P(x) − x²)/P(x)` and elliptic radicand `α/P(x)`. Keep all principal roots
separate; the prefactor in the ratio form has locally constant square.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- Both elliptic derivatives, with the nonconstant radicands made explicit. -/
theorem hasDerivAt_elliptic_scaled_arcsine {α β t : ℂ}
    (hP : α + β * t ^ 2 ∈ Complex.slitPlane)
    (hU : (α + β * t ^ 2 - t ^ 2) / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hV : α / (α + β * t ^ 2) ∈ Complex.slitPlane) :
    let P := fun x : ℂ => α + β * x ^ 2
    let U := fun x : ℂ => (P x - x ^ 2) / P x
    let V := fun x : ℂ => α / P x
    let w := fun x : ℂ => x / ComplexFunctions.sqrt (P x)
    let φ := fun x : ℂ => ComplexFunctions.arcsin (w x)
    let D := α / (P t * ComplexFunctions.sqrt (P t) * ComplexFunctions.sqrt (U t))
    (∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin (w x)) ∧
    (∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (φ x) β) ∧
    HasDerivAt (fun x => complexEllipticF (φ x) β) ((ComplexFunctions.sqrt (V t))⁻¹ * D) t ∧
    HasDerivAt (fun x => complexEllipticE (φ x) β) (ComplexFunctions.sqrt (V t) * D) t := by
  dsimp only
  let P := fun x : ℂ => α + β * x ^ 2
  let U := fun x : ℂ => (P x - x ^ 2) / P x
  let V := fun x : ℂ => α / P x
  let w := fun x : ℂ => x / ComplexFunctions.sqrt (P x)
  change P t ∈ Complex.slitPlane at hP
  change U t ∈ Complex.slitPlane at hU
  change V t ∈ Complex.slitPlane at hV
  change _ ∧ _ ∧ HasDerivAt _ ((ComplexFunctions.sqrt (V t))⁻¹ *
    (α / (P t * ComplexFunctions.sqrt (P t) * ComplexFunctions.sqrt (U t)))) t ∧
    HasDerivAt _ (ComplexFunctions.sqrt (V t) *
      (α / (P t * ComplexFunctions.sqrt (P t) * ComplexFunctions.sqrt (U t)))) t
  have hp0 := Complex.slitPlane_ne_zero hP
  have hs0 := sqrt_ne_zero_of_mem_slitPlane hP
  have hu0 := sqrt_ne_zero_of_mem_slitPlane hU
  have dI := hasDerivAt_id' t
  have dP : HasDerivAt P (2 * β * t) t :=
    (((dI.fun_pow 2).const_mul β).const_add α).congr_deriv (by simp; ring)
  have dS := dP.cpow_const (c := (2 : ℂ)⁻¹) hP
  have dU := (dP.sub (dI.fun_pow 2)).div dP hp0
  have dV := (dP.inv hp0).const_mul α
  have dw : HasDerivAt w (α / (P t * ComplexFunctions.sqrt (P t))) t := by
    refine (dI.div dS hs0).congr_deriv ?_
    dsimp only [ComplexFunctions.sqrt] at hs0 ⊢
    rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
    let s := ComplexFunctions.sqrt (P t)
    change (1 * s - t * ((2 : ℂ)⁻¹ * s⁻¹ * (2 * β * t))) / s ^ 2 = α / (P t * s)
    field_simp [show s ≠ 0 from hs0, hp0]
    rw [show s ^ 2 = P t from SymbolicDerivative.FnC.sqrt_sq _]
    dsimp only [P]
    ring
  have re : ∀ x : ℂ, P x ≠ 0 → 1 - w x ^ 2 = U x ∧ 1 - β * w x ^ 2 = V x := by
    intro x hx
    dsimp only [w, U, V]
    rw [div_pow, SymbolicDerivative.FnC.sqrt_sq]
    constructor <;> field_simp [hx]
    simp [P]
  let I := FieldInterpretation.complex.withHeadInterpretation .none
  have cut {z : ℂ} (hz : z ∈ Complex.slitPlane) : SquareRootDefinedAndNonzero I z :=
    ⟨⟨intValue?_two_complex, Or.inl hz⟩, Complex.slitPlane_ne_zero hz⟩
  have hPu := dP.continuousAt.eventually_ne hp0
  have h₁ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - w x ^ 2) := by
    filter_upwards [hPu, dU.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hU)] with x hx hu
    rw [(re x hx).1]
    exact cut hu
  have h₂ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - β * w x ^ 2) := by
    filter_upwards [hPu, dV.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hV)] with x hx hv
    rw [(re x hx).2]
    exact cut hv
  let C := EllipticIntegralDerivativeLaws.complex .none
  have dF := C.hasDerivAt_ellipticF_of_arcsin h₁ h₂ dw
  have dE := C.hasDerivAt_ellipticE_of_arcsin h₁ h₂ dw
  refine ⟨dF.1, dF.2.1, dF.2.2.congr_deriv ?_, dE.2.2.congr_deriv ?_⟩
  · change (ComplexFunctions.sqrt (1 - β * w t ^ 2))⁻¹ *
        ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (α / (P t * ComplexFunctions.sqrt (P t)))) = _
    rw [(re t hp0).1, (re t hp0).2]
    field_simp [hp0, hs0, hu0, sqrt_ne_zero_of_mem_slitPlane hV]
  · change ComplexFunctions.sqrt (1 - β * w t ^ 2) *
        ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * (α / (P t * ComplexFunctions.sqrt (P t)))) = _
    rw [(re t hp0).1, (re t hp0).2]
    field_simp [hp0, hs0, hu0]

/-- The principal-root ratio forms for the two elliptic primitives. -/
theorem hasDerivAt_elliptic_scaled_arcsine_ratio {α β k t : ℂ} (hα : α ≠ 0) (hk : k ≠ 0)
    (hP : α + β * t ^ 2 ∈ Complex.slitPlane)
    (hU : (α + β * t ^ 2 - t ^ 2) / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hV : α / (α + β * t ^ 2) ∈ Complex.slitPlane)
    (hA : k * (α + β * t ^ 2) * (α + β * t ^ 2 - t ^ 2) ∈ Complex.slitPlane) :
    let P := fun x : ℂ => α + β * x ^ 2
    let Q := fun x : ℂ => P x - x ^ 2
    let U := fun x : ℂ => Q x / P x
    let V := fun x : ℂ => α / P x
    let A := fun x : ℂ => k * P x * Q x
    let K := fun x : ℂ => ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
      (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (V x))
    let φ := fun x : ℂ => ComplexFunctions.arcsin (x / ComplexFunctions.sqrt (P x))
    HasDerivAt (fun x => K x * complexEllipticF (φ x) β) (ComplexFunctions.sqrt (A t))⁻¹ t ∧
    HasDerivAt (fun x => K x * complexEllipticE (φ x) β) (V t / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let P := fun x : ℂ => α + β * x ^ 2
  let Q := fun x : ℂ => P x - x ^ 2
  let U := fun x : ℂ => Q x / P x
  let V := fun x : ℂ => α / P x
  let A := fun x : ℂ => k * P x * Q x
  let K := fun x : ℂ => ComplexFunctions.sqrt (P x) * ComplexFunctions.sqrt (U x) /
    (ComplexFunctions.sqrt (A x) * ComplexFunctions.sqrt (V x))
  change P t ∈ Complex.slitPlane at hP
  change U t ∈ Complex.slitPlane at hU
  change V t ∈ Complex.slitPlane at hV
  change A t ∈ Complex.slitPlane at hA
  have hp : ContinuousAt P t := by fun_prop
  have hq : ContinuousAt Q t := by fun_prop
  have ha : ContinuousAt A t := by fun_prop
  have p0 := Complex.slitPlane_ne_zero hP
  have u0 := Complex.slitPlane_ne_zero hU
  have a0 := Complex.slitPlane_ne_zero hA
  have v0 := Complex.slitPlane_ne_zero hV
  have sp := sqrt_ne_zero_of_mem_slitPlane hP
  have su := sqrt_ne_zero_of_mem_slitPlane hU
  have sv := sqrt_ne_zero_of_mem_slitPlane hV
  have sa := sqrt_ne_zero_of_mem_slitPlane hA
  have cs (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt ComplexFunctions.sqrt z :=
    continuousAt_cpow_const hz
  have cu : ContinuousAt U t := hq.div hp p0
  have cv : ContinuousAt V t := continuousAt_const.div hp p0
  have hK : ContinuousAt K t := (((cs _ hP).comp hp).mul ((cs _ hU).comp cu)).div
    (((cs _ hA).comp ha).mul ((cs _ hV).comp cv)) (mul_ne_zero sa sv)
  have sq : ∀ᶠ x in 𝓝 t, K x ^ 2 = (k * α)⁻¹ := by
    filter_upwards [hp.eventually_ne p0, ha.eventually_ne a0] with x hpx hax
    have hqx : Q x ≠ 0 := fun h => hax (by simp [A, h])
    dsimp only [K]
    simp only [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [U, V, A]
    field_simp [hpx, hqx, hk, hα]
  have dK : HasDerivAt K 0 t := (hasDerivAt_const t (K t)).congr_of_eventuallyEq
    (eventually_const_of_sq hK (inv_ne_zero (mul_ne_zero hk hα)) sq)
  obtain ⟨-, -, dF, dE⟩ := hasDerivAt_elliptic_scaled_arcsine hP hU hV
  refine ⟨(dK.fun_mul dF).congr_deriv ?_, (dK.fun_mul dE).congr_deriv ?_⟩
  · simp only [zero_mul, zero_add]
    change K t * ((ComplexFunctions.sqrt (V t))⁻¹ *
      (α / (P t * ComplexFunctions.sqrt (P t) * ComplexFunctions.sqrt (U t)))) = (ComplexFunctions.sqrt (A t))⁻¹
    dsimp only [K]
    field_simp [p0, sp, su, sa, sv]
    rw [SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [V]
    field_simp [p0]
  · simp only [zero_mul, zero_add]
    change K t * (ComplexFunctions.sqrt (V t) *
      (α / (P t * ComplexFunctions.sqrt (P t) * ComplexFunctions.sqrt (U t)))) = V t / ComplexFunctions.sqrt (A t)
    dsimp only [K]
    field_simp [p0, sp, su, sa, sv]
    dsimp only [V]
    field_simp [p0]

/-- For the exterior family, the amplitude root and the elliptic kernel together exclude exactly
    the real and imaginary axes. Off those axes the arcsine radicand is automatically off its cut. -/
theorem scaled_arcsine_exterior_cuts {a b : ℝ} {x : ℂ} (ha : a < 0) (hb : b ≠ 0) :
    let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
    (P ∈ Complex.slitPlane ∧ (a : ℂ) / P ∈ Complex.slitPlane) ↔ (x ^ 2).im ≠ 0 := by
  dsimp only
  let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
  have him : P.im = b * (x ^ 2).im := by simp [P, Complex.mul_im]
  change P ∈ Complex.slitPlane ∧ (a : ℂ) / P ∈ Complex.slitPlane ↔ _
  constructor
  · rintro ⟨hp, hv⟩ hx
    have hpi : P.im = 0 := by simp [him, hx]
    have hpr := (Complex.mem_slitPlane_iff.1 hp).resolve_right (by simpa using hpi)
    have eqP : (P.re : ℂ) = P := Complex.ext (by simp) (by simpa using hpi.symm)
    rw [← eqP, ← Complex.ofReal_div, Complex.ofReal_mem_slitPlane] at hv
    exact (not_lt_of_ge (div_neg_of_neg_of_pos ha hpr).le) hv
  · intro hx
    have hp : P.im ≠ 0 := by rw [him]; exact mul_ne_zero hb hx
    refine ⟨Complex.mem_slitPlane_iff.2 (Or.inr hp), Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    have hp0 : P ≠ 0 := fun h => hp (by simp [h])
    exact mul_ne_zero ha.ne (div_ne_zero (neg_ne_zero.2 hp) (Complex.normSq_pos.2 hp0).ne')

/-- The third cut is redundant once the amplitude root and the elliptic kernel are off their cuts. -/
theorem scaled_arcsine_exterior_arc {a b : ℝ} {x : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : (x ^ 2).im ≠ 0) :
    let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
    (P - x ^ 2) / P ∈ Complex.slitPlane := by
  let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
  have hp : P.im ≠ 0 := by simpa [P, Complex.mul_im, hb] using hx
  have hp0 : P ≠ 0 := fun h => hp (by simp [h])
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hre : (P - x ^ 2) / P = ((1 - b⁻¹ : ℝ) : ℂ) + ((a / b : ℝ) : ℂ) * P⁻¹ := by
    push_cast
    field_simp [hp0, hb0]
    simp only [P]
    ring
  change (P - x ^ 2) / P ∈ Complex.slitPlane
  rw [hre]
  apply Complex.mem_slitPlane_iff.2 ∘ Or.inr
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, Complex.inv_im]
  exact mul_ne_zero (div_ne_zero ha hb) (div_ne_zero (neg_ne_zero.2 hp) (Complex.normSq_pos.2 hp0).ne')

/-- Exclude the two axes using only polynomial cut expressions. -/
def scaledArcsineAxisCuts (x : String) : List Expr :=
  let z := Expr.pow (.var x) (.int 2)
  [z, .app2 .mul (.int (-1)) z]

/-- The axes contain no open complex neighborhood, regardless of the integrand. -/
theorem branchCutsAreThin_scaledArcsineAxisCuts {E : HeadInterpretation ℂ} {x : String}
    {cs : List Condition} {F : Expr} :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      x cs F (scaledArcsineAxisCuts x) := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t _ e he => ?_
  simp only [scaledArcsineAxisCuts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  let K := PowerDerivativeLaws.complexWithHeads E
  rcases he with rfl | rfl
  · simp [DefinedWithPowers, evalWithPowers, K.pow_two, intValue?_two_complex]
    exact HasNonzeroDerivativeNear.sq t
  · simp [DefinedWithPowers, evalWithPowers, K.pow_two, intValue?_two_complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    exact ((HasNonzeroDerivativeNear.sq t).const_mul (by norm_num : (-1 : ℂ) ≠ 0)).congr (fun _ => (neg_one_mul _).symm)

/-- Square roots of points in the same open half-plane can be divided without a sign change. -/
theorem complex_sqrt_div_of_same_im_sign {u v : ℂ} (h : 0 < u.im * v.im) :
    ComplexFunctions.sqrt (u / v) = ComplexFunctions.sqrt u / ComplexFunctions.sqrt v := by
  have hu : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (left_ne_zero_of_mul h.ne'))
  have hv : v ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (right_ne_zero_of_mul h.ne'))
  have hru := re_sqrt_pos_of_mem_slitPlane hu
  have hrv := re_sqrt_pos_of_mem_slitPlane hv
  have im_sqrt_sq (z : ℂ) : 2 * (ComplexFunctions.sqrt z).re * (ComplexFunctions.sqrt z).im = z.im := by
    calc
      _ = ((ComplexFunctions.sqrt z) ^ 2).im := by rw [pow_two, Complex.mul_im]; ring
      _ = _ := congrArg Complex.im (SymbolicDerivative.FnC.sqrt_sq z)
  have him : 0 < (ComplexFunctions.sqrt u).im * (ComplexFunctions.sqrt v).im := by
    have he : u.im * v.im =
        (4 * (ComplexFunctions.sqrt u).re * (ComplexFunctions.sqrt v).re) *
          ((ComplexFunctions.sqrt u).im * (ComplexFunctions.sqrt v).im) := by
      rw [← im_sqrt_sq u, ← im_sqrt_sq v]
      ring
    rw [he] at h
    exact pos_of_mul_pos_right h (by positivity)
  apply complex_functions_sqrt_eq_of_sq_eq
  · rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    have hn := Complex.normSq_pos.2 (sqrt_ne_zero_of_mem_slitPlane hv)
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_neg, sub_neg_eq_add]
    exact div_pos (add_pos (mul_pos hru hrv) him) hn
  · rw [div_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq]

/-- Exterior quartic ratio and split-root prefactors agree on both half-planes of `x²`. -/
theorem scaled_arcsine_exterior_split_root {a b : ℝ} {x : ℂ} (ha : a < 0) (hb : 0 < b)
    (hx : (x ^ 2).im ≠ 0) :
    let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
    let Q := P - x ^ 2
    ComplexFunctions.sqrt (Q / (a : ℂ)) =
      ComplexFunctions.sqrt (Q / P) / ComplexFunctions.sqrt ((a : ℂ) / P) := by
  let P : ℂ := (a : ℂ) + (b : ℂ) * x ^ 2
  let Q := P - x ^ 2
  have hi : P.im ≠ 0 := by simpa [P, Complex.mul_im, hb.ne'] using hx
  have hp : P ≠ 0 := fun h => hi (by simp [h])
  have hn := Complex.normSq_pos.2 hp
  have hq : (Q / P).im = (a / b) * (-P.im / Complex.normSq P) := by
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have he : Q / P = ((1 - b⁻¹ : ℝ) : ℂ) + ((a / b : ℝ) : ℂ) * P⁻¹ := by
      push_cast
      field_simp [hp, hb0]
      dsimp only [P, Q]
      ring
    rw [he]
    simp [Complex.mul_im, Complex.inv_im]
  have hv : ((a : ℂ) / P).im = a * (-P.im / Complex.normSq P) := by
    rw [div_eq_mul_inv]
    simp [Complex.mul_im, Complex.inv_im]
  have hs : 0 < (Q / P).im * ((a : ℂ) / P).im := by
    rw [hq, hv, show ∀ y : ℝ, a / b * y * (a * y) = (a * a / b) * y ^ 2 from fun y => by ring]
    exact mul_pos (div_pos (mul_pos_of_neg_of_neg ha ha) hb)
      (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.2 hi) hn.ne'))
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne
  change ComplexFunctions.sqrt (Q / (a : ℂ)) = _
  rw [← complex_sqrt_div_of_same_im_sign hs]
  congr 1
  field_simp [hp, ha0]

end OSR.Toolkit
