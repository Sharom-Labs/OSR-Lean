module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.EllipticSingleArctanQuartic
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.WithExt
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticPrincipalKernelCharts
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Linear complex arcsine for a factored even quartic -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- For the amplitude `arcsin(q x)`, keep the two principal roots from the printed
prefactor separate. The same prefactor works for both elliptic integrals. -/
theorem hasDerivAt_elliptic_linear_arcsine_quartic {a q r t : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hu : 1 - (q * t) ^ 2 ∈ Complex.slitPlane) (hv : 1 - r * t ^ 2 ∈ Complex.slitPlane)
    (hA : a * (1 - (q * t) ^ 2) * (1 - r * t ^ 2) ∈ Complex.slitPlane) :
    let U := fun x : ℂ => 1 - (q * x) ^ 2
    let V := fun x : ℂ => 1 - r * x ^ 2
    let A := fun x : ℂ => a * U x * V x
    let K := fun x : ℂ => ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) /
      (q * ComplexFunctions.sqrt (A x))
    let φ := fun x : ℂ => ComplexFunctions.arcsin (q * x)
    let m := r / q ^ 2
    (∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation .none).fnDefined .arcsin (q * x)) ∧
    (∀ᶠ x in 𝓝 t, ComplexEllipticFDomain (φ x) m) ∧
    HasDerivAt (fun x => K x * complexEllipticF (φ x) m) (ComplexFunctions.sqrt (A t))⁻¹ t ∧
    HasDerivAt (fun x => K x * complexEllipticE (φ x) m) (V t / ComplexFunctions.sqrt (A t)) t := by
  dsimp only
  let U := fun x : ℂ => 1 - (q * x) ^ 2
  let V := fun x : ℂ => 1 - r * x ^ 2
  let A := fun x : ℂ => a * U x * V x
  let K := fun x : ℂ => ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) /
    (q * ComplexFunctions.sqrt (A x))
  let m := r / q ^ 2
  change U t ∈ Complex.slitPlane at hu
  change V t ∈ Complex.slitPlane at hv
  change A t ∈ Complex.slitPlane at hA
  have cu : ContinuousAt U t := by fun_prop
  have cv : ContinuousAt V t := by fun_prop
  have ca : ContinuousAt A t := by fun_prop
  have su := sqrt_ne_zero_of_mem_slitPlane hu
  have sv := sqrt_ne_zero_of_mem_slitPlane hv
  have sa := sqrt_ne_zero_of_mem_slitPlane hA
  have cs (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt ComplexFunctions.sqrt z :=
    continuousAt_cpow_const hz
  have ck : ContinuousAt K t := (((cs _ hu).comp cu).mul ((cs _ hv).comp cv)).div
    (((cs _ hA).comp ca).const_mul q) (mul_ne_zero hq sa)
  have hs : ∀ᶠ x in 𝓝 t, K x ^ 2 = (a * q ^ 2)⁻¹ := by
    filter_upwards [cu.eventually_ne (Complex.slitPlane_ne_zero hu), cv.eventually_ne (Complex.slitPlane_ne_zero hv)] with x hx hy
    dsimp only [K]
    simp only [div_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq]
    dsimp only [A]
    field_simp [ha, hq, hx, hy]
  have dk := (hasDerivAt_const t (K t)).congr_of_eventuallyEq
    (eventually_const_of_sq ck (inv_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hq))) hs)
  let I := FieldInterpretation.complex.withHeadInterpretation .none
  have cut {z : ℂ} (hz : z ∈ Complex.slitPlane) : SquareRootDefinedAndNonzero I z :=
    ⟨⟨intValue?_two_complex, Or.inl hz⟩, Complex.slitPlane_ne_zero hz⟩
  have eV (x : ℂ) : 1 - m * (q * x) ^ 2 = V x := by
    dsimp only [m, V]
    rw [mul_pow]
    field_simp [hq]
  have h₁ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (q * x) ^ 2) :=
    (cu.eventually (Complex.isOpen_slitPlane.mem_nhds hu)).mono fun _ hx => cut hx
  have h₂ : ∀ᶠ x in 𝓝 t, SquareRootDefinedAndNonzero I (1 - m * (q * x) ^ 2) := by
    simp_rw [eV]
    exact (cv.eventually (Complex.isOpen_slitPlane.mem_nhds hv)).mono fun _ hx => cut hx
  let C := EllipticIntegralDerivativeLaws.complex .none
  have dw : HasDerivAt (fun x : ℂ => q * x) q t := by simpa using (hasDerivAt_id' t).const_mul q
  have dF := C.hasDerivAt_ellipticF_of_arcsin h₁ h₂ dw
  have dE := C.hasDerivAt_ellipticE_of_arcsin h₁ h₂ dw
  refine ⟨dF.1, dF.2.1, (dk.fun_mul dF.2.2).congr_deriv ?_, (dk.fun_mul dE.2.2).congr_deriv ?_⟩
  · simp only [zero_mul, zero_add]
    change K t * ((ComplexFunctions.sqrt (1 - m * (q * t) ^ 2))⁻¹ * ((ComplexFunctions.sqrt (U t))⁻¹ * q)) = _
    rw [eV]
    dsimp only [K]
    change _ = (ComplexFunctions.sqrt (A t))⁻¹
    field_simp [hq, su, sv, sa]
  · simp only [zero_mul, zero_add]
    change K t * (ComplexFunctions.sqrt (1 - m * (q * t) ^ 2) * ((ComplexFunctions.sqrt (U t))⁻¹ * q)) = _
    rw [eV]
    dsimp only [K]
    change _ = V t / ComplexFunctions.sqrt (A t)
    field_simp [hq, su, sa]
    exact SymbolicDerivative.FnC.sqrt_sq _

/-- The normalized factors of the even quartic and the parameter of its linear arcsine. -/
theorem linear_arcsine_quartic_coefficients (E : HeadInterpretation ℂ) {a b c s : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hsq : s ^ 2 = b ^ 2 + -(4 * a * c))
    (hp : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (-((b + s) * a⁻¹))) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let p := -((b + s) * (a⁻¹ * 2⁻¹))
    let q := I.root p 2
    let r := -((b + -s) * (a⁻¹ * 2⁻¹))
    I.rootDefined p 2 ∧ q ≠ 0 ∧ r ≠ 0 ∧ b + s ≠ 0 ∧ q ^ 2 = p ∧
      b = -(a * (q ^ 2 + r)) ∧ c = a * q ^ 2 * r ∧
      (b + -s) * (b + s)⁻¹ = r / q ^ 2 := by
  dsimp only
  have hsq' : (-s) ^ 2 = (-b) ^ 2 + -(4 * a * c) := by simpa only [neg_sq] using hsq
  obtain ⟨hQ, hq0, hr0, _, hbs, hq2, hb, hcf, _⟩ :=
    single_arctan_quartic_coefficients E ha hc (neg_ne_zero.mpr hs) hsq' (by simpa only [← neg_add, neg_mul] using hp)
  have hsum : -b + -s = -(b + s) := (neg_add _ _).symm
  have hdiff : -b - -s = -(b + -s) := by ring
  simp only [hsum, hdiff, neg_mul] at hQ hq0 hr0 hbs hq2 hb hcf
  refine ⟨hQ, hq0, hr0, neg_ne_zero.mp hbs, hq2, neg_inj.mp ?_, hcf, ?_⟩
  · simpa only [neg_neg] using hb
  · rw [hq2]
    field_simp [ha, neg_ne_zero.mp hbs]

/-- Neither of the normalized factors can lie on its cut throughout an open set. -/
theorem branchCutsAreThin_of_linear_arcsine_quartic {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr}
    (h : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      env "a" ≠ 0 ∧ env "c" ≠ 0 ∧ (FieldInterpretation.complex.withHeadInterpretation E).lt 0
        (env "b" ^ 2 + -(4 * env "a" * env "c"))) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [quarticArctanCut false, quarticArctanCut true] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
  obtain ⟨ha, hc0, hΔ⟩ := h env hc
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := EllipticRadicandLaws.complex E
  obtain ⟨hD, _⟩ := L.pos _ hΔ
  let s := (FieldInterpretation.complex.withHeadInterpretation E).root
    (env "b" ^ 2 + -(4 * env "a" * env "c")) 2
  have hsq : s ^ 2 = env "b" ^ 2 + -(4 * env "a" * env "c") := L.sq _ hD
  have qab (neg : Bool) :
      let z := if neg then -s else s
      (∀ᶠ v in 𝓝 t, DefinedWithPowers _ (PowerExtension.complexWithHeads E) (Function.update env "x" v) (quarticArctanCut neg)) ∧
      HasNonzeroDerivativeNear t (fun v => evalWithPowers _ (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) (quarticArctanCut neg)) := by
    dsimp only
    let z := if neg then -s else s
    have hz : env "b" + z ≠ 0 := by
      have hz2 : z ^ 2 = env "b" ^ 2 + -(4 * env "a" * env "c") := by cases neg <;> simpa [z] using hsq
      intro hzero
      rw [eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hzero : z + env "b" = 0), neg_sq] at hz2
      exact (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) ha) hc0) (by linear_combination hz2)
    constructor
    · apply Eventually.of_forall
      intro v
      cases neg <;> simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, ha, hD]
    · refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hz
        (mul_ne_zero (inv_ne_zero ha) (by norm_num : (2 : ℂ)⁻¹ ≠ 0)))).const_add 1).congr fun v => ?_
      cases neg <;> simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        evalWithPowers, K.pow_two, K.pow_neg_one, s, z] <;> field_simp [ha]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact qab false
  · exact qab true

/-- The normalized factors of the even quartic and the parameter of its linear arcsine. -/
theorem linear_arcsine_quartic_coefficients_of_root {a b c s q : ℂ}
    (ha : a ≠ 0) (hsq : s ^ 2 = b ^ 2 + -(4 * a * c))
    (hq2 : q ^ 2 = -((b + s) * (a⁻¹ * 2⁻¹))) (hq0 : q ≠ 0) :
    let r := -((b + -s) * (a⁻¹ * 2⁻¹))
    b + s ≠ 0 ∧ b = -(a * (q ^ 2 + r)) ∧ c = a * q ^ 2 * r ∧
      (b + -s) * (b + s)⁻¹ = r / q ^ 2 := by
  dsimp only
  have hb : b + s ≠ 0 := by
    intro hb
    apply pow_ne_zero 2 hq0
    rw [hq2, hb]; simp
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [hq2]; field_simp [ha]; ring
  · rw [hq2]; field_simp [ha]; linear_combination hsq
  · rw [hq2]; field_simp [ha, hb]

/-- Around each point where the source exists, both written factors avoid their cuts
on points arbitrarily close by. Constant discriminant roots have their principal values. -/
theorem principal_cuts_of_linear_arcsine_quartic (E : HeadInterpretation ℂ) (env : String → ℂ)
    {F : Expr} {t : ℂ} (ha : env "a" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex ["x"] (Function.update env "x" v) F) :
    ∃ᶠ u in 𝓝 t, ∀ᶠ v in 𝓝 u, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex ["x"] (Function.update env "x" v)
        (undefinedOnBranchCutsOf F [quarticArctanCut false, quarticArctanCut true]) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let s := I.root (env "b" ^ 2 + -(4 * env "a" * env "c")) 2
  have h := frequently_on_kernel_chart (es := [quarticArctanCut false, quarticArctanCut true])
    (A := fun e v => HasValueOffCuts I P .complex ["x"] (Function.update env "x" v) e)
    (f := fun e v => evalWithPowers I P (Function.update env "x" v) e)
  apply (h ?_ t |>.and_eventually hF.eventually_nhds).mono
  · rintro u ⟨h1, h2⟩
    filter_upwards [h1, h2] with v hv hw using hasValueOffCuts_undefinedOnBranchCutsOf hw hv
  intro t₀
  apply Eventually.of_forall
  intro u e he
  have q (neg : Bool) :
      (∀ᶠ v in 𝓝 u, HasValueOffCuts I P .complex ["x"] (Function.update env "x" v) (quarticArctanCut neg)) ∧
      (HasNonzeroDerivativeNear u (fun v => evalWithPowers I P (Function.update env "x" v) (quarticArctanCut neg)) ∨
        ∀ᶠ v in 𝓝 u, evalWithPowers I P (Function.update env "x" v) (quarticArctanCut neg) ∈ Complex.slitPlane) := by
    let z := if neg then -s else s
    refine ⟨Eventually.of_forall (fun v => ?_), ?_⟩
    · cases neg <;> simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
        HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
        I, P, intValue?_two_complex, intValue?_neg_one_complex, ha]
    have ee (v : ℂ) : evalWithPowers I P (Function.update env "x" v) (quarticArctanCut neg) =
          (env "b" + z) * ((env "a")⁻¹ * 2⁻¹) * v ^ 2 + 1 := by
        cases neg <;> simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
          evalWithPowers, K.pow_two, K.pow_neg_one, I, P, s, z] <;> field_simp [ha] <;> ring
    by_cases hz : env "b" + z = 0
    · right
      exact Eventually.of_forall fun v => by simp [ee, hz]
    left
    exact (((HasNonzeroDerivativeNear.sq u).const_mul (mul_ne_zero hz
        (mul_ne_zero (inv_ne_zero ha) (by norm_num : (2 : ℂ)⁻¹ ≠ 0)))).const_add 1).congr fun v => by rw [ee, add_comm]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact q false
  · exact q true

end OSR.Toolkit
