module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticArctan
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Single-arctangent elliptic primitives for factored even quartics -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- The normalized radicand for the factored quartic at a single arctangent. -/
theorem single_arctan_quartic_radicand {q r x : ℂ} (hq : q ≠ 0) (hu : 1 + (q * x) ^ 2 ≠ 0) :
    (1 + r * x ^ 2) / (1 + (q * x) ^ 2) =
      1 - (1 - r / q ^ 2) * ((q * x) ^ 2 / (1 + (q * x) ^ 2)) := by
  apply (div_eq_iff hu).2
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hu]
  field_simp [hq]
  ring

/-- The two primitives with the same principal-root prefactor for a factored even quartic. -/
theorem hasDerivAt_elliptic_single_arctan_quartic {a q r t : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hu : 1 + (q * t) ^ 2 ∈ Complex.slitPlane)
    (hA : a * (1 + (q * t) ^ 2) * (1 + r * t ^ 2) ∈ Complex.slitPlane)
    (hV : (1 + r * t ^ 2) / (1 + (q * t) ^ 2) ∈ Complex.slitPlane) :
    let U := fun x : ℂ => 1 + (q * x) ^ 2
    let W := fun x : ℂ => 1 + r * x ^ 2
    let A := fun x : ℂ => a * U x * W x
    let V := fun x : ℂ => W x / U x
    let K := fun x : ℂ => U x * ComplexFunctions.sqrt (V x) * (ComplexFunctions.sqrt (A x))⁻¹
    let m := 1 - r / q ^ 2
    ComplexEllipticFDomain (ComplexFunctions.arctan (q * t)) m ∧
      HasDerivAt (fun x => q⁻¹ * (K x * complexEllipticF (ComplexFunctions.arctan (q * x)) m)) (ComplexFunctions.sqrt (A t))⁻¹ t ∧
      HasDerivAt (fun x => x * W x / (r * ComplexFunctions.sqrt (A x)) -
        (q * r)⁻¹ * (K x * complexEllipticE (ComplexFunctions.arctan (q * x)) m)) (t ^ 2 / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let W := fun x : ℂ => 1 + r * x ^ 2
  let A := fun x : ℂ => a * U x * W x
  let V := fun x : ℂ => W x / U x
  let m := 1 - r / q ^ 2
  have ht : U t ≠ 0 := Complex.slitPlane_ne_zero hu
  have hAn : ComplexFunctions.sqrt (A t) ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hA
  have hVn : ComplexFunctions.sqrt (V t) ≠ 0 := sqrt_ne_zero_of_mem_slitPlane hV
  have dI := hasDerivAt_id' t
  have dy : HasDerivAt (fun x : ℂ => q * x) q t := by simpa using dI.const_mul q
  have dU : HasDerivAt U (2 * q ^ 2 * t) t :=
    (dy.fun_pow 2 |>.const_add 1).congr_deriv (by ring)
  have dW : HasDerivAt W (2 * r * t) t :=
    ((dI.fun_pow 2).const_mul r |>.const_add 1).congr_deriv (by simp; ring)
  have dA := (dU.const_mul a).fun_mul dW
  have hVc := (dW.div dU ht).continuousAt
  have hfac : ∀ᶠ x in 𝓝 t, A x = a * U x ^ 2 * V x := by
    filter_upwards [dU.continuousAt.eventually_ne ht] with x hx
    dsimp only [A, V]
    field_simp [hx]
  have dK := hasDerivAt_complex_scaled_root_quotient ha dU.continuousAt hVc dA.continuousAt hV hA hfac
  have hs : 1 - m * Complex.sin (ComplexFunctions.arctan (q * t)) ^ 2 = V t := by
    rw [sin_sq_complex_arctan hu]
    exact (single_arctan_quartic_radicand (r := r) hq ht).symm
  have hd : ComplexEllipticFDomain (ComplexFunctions.arctan (q * t)) m :=
    ⟨hs ▸ hV, fun h => False.elim ((div_ne_zero hr (pow_ne_zero 2 hq)) (by dsimp [m] at h; linear_combination -h))⟩
  have da := hasDerivAt_complex_arctan_of_mem_slitPlane dy hu
  have dF := (hasDerivAt_complexEllipticF hd).comp t da
  have dE := (hasDerivAt_complexEllipticE hd.1).comp t da
  have dF' : HasDerivAt _ (ComplexFunctions.sqrt (A t))⁻¹ t :=
    ((dK.fun_mul dF).const_mul q⁻¹).congr_deriv (by
      simp only [Function.comp_apply, hs, zero_mul, zero_add]
      change q⁻¹ * (U t * ComplexFunctions.sqrt (V t) * (ComplexFunctions.sqrt (A t))⁻¹ *
        ((ComplexFunctions.sqrt (V t))⁻¹ * ((U t)⁻¹ * q))) = _
      field_simp [hq, ht, hAn, hVn])
  have dE' : HasDerivAt _ (q * V t * (ComplexFunctions.sqrt (A t))⁻¹) t :=
    (dK.fun_mul dE).congr_deriv (by
      simp only [Function.comp_apply, hs, zero_mul, zero_add]
      change U t * ComplexFunctions.sqrt (V t) * (ComplexFunctions.sqrt (A t))⁻¹ *
        (ComplexFunctions.sqrt (V t) * ((U t)⁻¹ * q)) = _
      calc
        _ = q * ComplexFunctions.sqrt (V t) ^ 2 * (ComplexFunctions.sqrt (A t))⁻¹ := by
          field_simp [ht]
        _ = _ := by rw [SymbolicDerivative.FnC.sqrt_sq])
  have hn := sqrt_ne_zero_of_mem_slitPlane hA
  have dS := dA.cpow_const (c := (2 : ℂ)⁻¹) hA
  have dAlg := (dI.fun_mul dW).div (dS.const_mul r) (mul_ne_zero hr hn)
  refine ⟨hd, dF', (dAlg.sub (dE'.const_mul (q * r)⁻¹)).congr_deriv ?_⟩
  dsimp only [ComplexFunctions.sqrt] at hn ⊢
  rw [show (2 : ℂ)⁻¹ - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  let z := ComplexFunctions.sqrt (A t)
  have hz : z ^ 2 = A t := SymbolicDerivative.FnC.sqrt_sq _
  change ((1 * W t + t * (2 * r * t)) * (r * z) - t * W t * (r *
    ((2 : ℂ)⁻¹ * z⁻¹ * (a * (2 * q ^ 2 * t) * W t + a * U t * (2 * r * t))))) / (r * z) ^ 2 -
    (q * r)⁻¹ * (q * V t * z⁻¹) = t ^ 2 / z
  dsimp only [V]
  field_simp [hq, hr, show z ≠ 0 from hn, ht]
  rw [hz]
  dsimp [A, U, W]
  ring

/-- The two single-arctangent cuts are thin whenever their expression evaluations have the
standard rational forms. The second cut is considered only after excluding poles of its radicand. -/
theorem branchCutsAreThin_of_single_arctan_quartic {E : HeadInterpretation ℂ} {x : String} {cs : List Condition}
    {F U V : Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) →
      let I := FieldInterpretation.complex.withHeadInterpretation E
      let P := PowerExtension.complexWithHeads E
      ∃ q m : ℂ, q ≠ 0 ∧ m ≠ 0 ∧
        (∀ v : ℂ, DefinedWithPowers I P (Function.update env x v) U ∧
          evalWithPowers I P (Function.update env x v) U = 1 + (q * v) ^ 2) ∧
        (∀ v : ℂ, 1 + (q * v) ^ 2 ≠ 0 → DefinedWithPowers I P (Function.update env x v) V ∧
          evalWithPowers I P (Function.update env x v) V =
            1 - m * ((q * v) ^ 2 / (1 + (q * v) ^ 2)))) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      x cs F [V, U] := by
  refine BranchCutsAreThin.cons (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_)
    (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_)
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨q, m, hq, hm, hU, hV⟩ := h env hc
    refine ⟨.of_forall fun v => (hU v).1, ?_⟩
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (pow_ne_zero 2 hq)).const_add 1).congr fun v => ?_
    simpa only [mul_pow] using (hU v).2
  · intro env hc t hF e he
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨q, m, hq, hm, hU, hV⟩ := h env hc
    have hU0 : ∀ᶠ v in 𝓝 t, 1 + (q * v) ^ 2 ≠ 0 := hF.mono fun v hv => by
      have hs := ((definedWithPowers_undefinedOnBranchCutsOf_complex F [U]).1 hv).2 U (by simp)
      exact (hU v).2 ▸ Complex.slitPlane_ne_zero hs.2
    refine ⟨hU0.mono fun v hv => (hV v hv).1, ?_⟩
    obtain ⟨d, hd⟩ := single_arctan_radicand_hasNonzeroDerivativeNear hm hq hU0
    refine ⟨d, ?_⟩
    filter_upwards [hd, nhdsWithin_le_nhds hU0] with v hv hu
    refine ⟨hv.1.congr_of_eventuallyEq ?_, hv.2⟩
    have hC : ContinuousAt (fun y : ℂ => 1 + (q * y) ^ 2) v := by fun_prop
    exact (hC.eventually_ne hu).mono fun y hy => (hV y hy).2

/-- The discriminant of the quadratic in `x²`. -/
def quarticArctanDiscriminant : Expr :=
  .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))

/-- `b ± sqrt(b² - 4ac)`, with `negative` selecting the minus sign. -/
def quarticArctanCoefficient (negative : Bool) : Expr :=
  let s := Expr.app2 .root quarticArctanDiscriminant (.int 2)
  .app2 .add (.var "b") (if negative then .app2 .mul (.int (-1)) s else s)

/-- `2a + (b ± sqrt(b² - 4ac))x²`. -/
def quarticArctanFactor (negative : Bool) : Expr :=
  .app2 .add (.app2 .mul (.int 2) (.var "a"))
    (.app2 .mul (quarticArctanCoefficient negative) (.pow (.var "x") (.int 2)))

/-- The arctangent's cut radicand, normalized to take the value one at zero. -/
def quarticArctanCut (negative : Bool) : Expr :=
  .app2 .mul (quarticArctanFactor negative) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))

/-- The elliptic kernel's cut radicand is the ratio of the two factors. -/
def quarticArctanEllipticCut (negative : Bool) : Expr :=
  .app2 .mul (quarticArctanFactor (!negative)) (.pow (quarticArctanFactor negative) (.int (-1)))

/-- Coefficients obtained by choosing either sign of the discriminant square root. -/
theorem single_arctan_quartic_coefficients (E : HeadInterpretation ℂ) {a b c s : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hsq : s ^ 2 = b ^ 2 + -(4 * a * c))
    (hp : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 ((b + s) * a⁻¹)) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let q := I.root ((b + s) * (a⁻¹ * 2⁻¹)) 2
    let r := (b - s) * (a⁻¹ * 2⁻¹)
    let m := 2 * s * (b + s)⁻¹
    I.rootDefined ((b + s) * (a⁻¹ * 2⁻¹)) 2 ∧ q ≠ 0 ∧ r ≠ 0 ∧ m ≠ 0 ∧ b + s ≠ 0 ∧
      q ^ 2 = (b + s) * (a⁻¹ * 2⁻¹) ∧ b = a * (q ^ 2 + r) ∧ c = a * q ^ 2 * r ∧ m = 1 - r / q ^ 2 := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let R := EllipticRadicandLaws.complex E
  let z := (b + s) * a⁻¹
  have hz : I.lt 0 z := hp
  obtain ⟨-, hzim, hzre⟩ := hz
  have hpos : I.lt 0 (z * 2⁻¹) := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [Complex.mul_im]
    · norm_num [Complex.mul_im, hzim]
    · norm_num [Complex.mul_re] at *
      positivity
  have hpos' : I.lt 0 ((b + s) * (a⁻¹ * 2⁻¹)) := by simpa only [z, mul_assoc] using hpos
  obtain ⟨hD, hj⟩ := R.pos _ hpos'
  have hq2 := R.sq _ hD
  have hbs : b + s ≠ 0 := fun h => hj (by rw [h, zero_mul])
  have hbr : b - s ≠ 0 := by
    intro h
    have h' : b = s := sub_eq_zero.1 h
    rw [h'] at hsq
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha) hc) (by linear_combination hsq)
  refine ⟨hD, R.root_ne_zero hD hj, mul_ne_zero hbr (mul_ne_zero (inv_ne_zero ha) (by norm_num)),
    mul_ne_zero (mul_ne_zero (by norm_num) hs) (inv_ne_zero hbs), hbs, hq2, ?_, ?_, ?_⟩
  · rw [hq2]; field_simp [ha]; ring
  · rw [hq2]; field_simp [ha]; linear_combination hsq
  · rw [hq2]; field_simp [ha, hbs]; ring

end OSR.Toolkit
