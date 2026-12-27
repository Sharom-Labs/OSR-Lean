module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules019To046
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def conjugateCosecantFirstRadicand : Expr := (.app2 .mul (.var "c") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
def conjugateCosecantSecondRadicand : Expr := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))

/-- The printed elliptic E primitive, off its two varying square-root cuts. -/
def rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts"
    offCutComplex := [conjugateCosecantFirstRadicand,conjugateCosecantSecondRadicand] }

def rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [ellipticE]

private theorem double_mem_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : 2*z ∈ Complex.slitPlane := by
  rcases h with h | h
  · left; simpa using mul_pos (by norm_num : (0:ℝ)<2) h
  · right; simpa using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h

private theorem sqrt_double (z : ℂ) : ComplexFunctions.sqrt (2*z) = ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt z := by
  simp only [ComplexFunctions.sqrt,one_div]
  apply Complex.mul_cpow
  simpa [Complex.arg_ofReal_of_nonneg] using Complex.arg_mem_Ioc z

private theorem conjugate_cosecant_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF r hr => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex,intValue?_neg_one_complex] at hc hF
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c, hd' : env "d" = d,
    he' : env "e" = e, hf' : env "f" = f at *
  obtain ⟨hn,hab,hcd,hf,_,_,hc,hd⟩ := hc
  have hplus : b*c+a*d ≠ 0 := by
    intro h
    apply hab
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination (a*d-b*c)*h + b^2*hcd
  have hs := hF.1.1
  have hv := hF.2.2.mono fun _ hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have hk := cosecant_hasNonzeroDerivativeNear (e := e) hf hs
  simp only [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨(hs.and hv).mono (fun v ⟨hsv,hvv⟩ => ?_), (((hk.ratio (α := 1) (β := 0)
      (by simpa using neg_ne_zero.mpr hd) hv).const_mul hc).congr fun v => ?_)⟩
    · simp [conjugateCosecantFirstRadicand,DefinedWithPowers,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hsv,hvv,hc',hd',he',hf',intValue?_neg_one_complex]
    · simp [conjugateCosecantFirstRadicand,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hc',hd',he',hf']
  · refine ⟨(hs.and hv).mono (fun v ⟨hsv,hvv⟩ => ?_), (((hk.ratio (α := a) (β := b) hn hv).const_mul
      (mul_ne_zero (mul_ne_zero hc hd) (inv_ne_zero hplus))).congr fun v => ?_)⟩
    · simp [conjugateCosecantSecondRadicand,DefinedWithPowers,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hsv,hvv,ha',hb',hc',hd',he',hf',hplus,intValue?_neg_one_complex]
    · simp [conjugateCosecantSecondRadicand,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,ha',hb',hc',hd',he',hf',mul_inv]; ring

set_option maxHeartbeats 800000 in
/-- RUBI 4.5.2.2 #19 over ℂ. At `a = 3, b = c = d = f = 1, e = π/6, x = 0`, the two cut radicands are `1/3` and `5/12`. -/
theorem rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => conjugate_cosecant_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormAwayFromBranchCuts,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm,conjugateCosecantFirstRadicand,conjugateCosecantSecondRadicand,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,K.pow_two,K.pow_neg_one,he,hd,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex,intValue?_neg_one_complex,mul_inv] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hn,hab,hcd,hf,_,_,hc,hd⟩ := hc
  let N := b*c+a*d
  let S := fun v => ComplexFunctions.csc (e+f*v)
  let C := fun v => Complex.cot (e+f*v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let w := fun v => c*C v*(V v)⁻¹
  let m := (a*d + -(b*c))*N⁻¹
  let X := fun v => c*(V v)⁻¹
  let Y := fun v => c*d*U v*(N⁻¹*(V v)⁻¹)
  have hN : N ≠ 0 := by
    intro h
    apply hab
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    dsimp only [N] at h
    linear_combination (a*d-b*c)*h + b^2*hcd
  have hs := hF.1.1
  have hV : ∀ᶠ v in 𝓝 t, V v ≠ 0 := hF.2.2.mono fun _ hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have hXY : ∀ᶠ v in 𝓝 t, X v ∈ Complex.slitPlane ∧ Y v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2] with v h1 h2
    exact ⟨h1, by simpa only [Y,mul_comm (N⁻¹) ((V v)⁻¹)] using h2⟩
  have hU : ∀ᶠ v in 𝓝 t, U v ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2,hXY] with v hv h
    refine hv.resolve_right fun h0 => Complex.slitPlane_ne_zero h.2 ?_
    change U v = 0 at h0
    simp only [Y,h0,mul_zero,zero_mul]
  have fac (v : ℂ) (hv : Complex.sin (e+f*v) ≠ 0) (hVv : V v ≠ 0) :
      1-w v^2 = 2*X v ∧ 1-m*w v^2 = 2*Y v := by
    have h := neg_cot_sq_eq_one_sub_csc_sq hv
    change -C v^2 = 1-S v^2 at h
    constructor
    · dsimp only [w,X]
      field_simp [hVv]
      dsimp only [V]
      linear_combination c^2*h - (S v)^2*hcd
    · dsimp only [m,w,Y]
      field_simp [hVv,hN]
      dsimp only [N,U,V]
      linear_combination -(b*c-a*d)*c^2*h + (b*c-a*d)*(S v)^2*hcd
  have ht : HasDerivAt (fun v => e+f*v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hS : HasDerivAt S (-(S t*C t*f)) t := by
    refine (cosecant_deriv hs.self_of_nhds).congr_deriv ?_
    simp [S,C,ComplexFunctions.csc,Complex.cot_eq_cos_div_sin,div_eq_mul_inv,inv_pow]
    ring
  have hcSq := neg_cot_sq_eq_one_sub_csc_sq hs.self_of_nhds
  change -C t^2 = 1-S t^2 at hcSq
  have hCot : HasDerivAt C (-(S t^2*f)) t := by
    have hc' := (ht.ccos.fun_div ht.csin hs.self_of_nhds)
    refine (hc'.congr_of_eventuallyEq (.of_forall fun v => Complex.cot_eq_cos_div_sin _)).congr_deriv ?_
    simp only [S,ComplexFunctions.csc,div_pow,one_pow]
    field_simp [hs.self_of_nhds]
    linear_combination -Complex.sin_sq_add_cos_sq (e+f*t)
  have dU := ((hS.const_mul b).const_add a).differentiableAt
  have dV := (hS.const_mul d).const_add c
  have dv0 := hV.self_of_nhds
  have dw : HasDerivAt w (-(d*f*S t*(V t)⁻¹)) t := by
    refine ((hCot.const_mul c).fun_mul (dV.fun_inv dv0)).congr_deriv ?_
    change c*(-(S t^2*f))*(V t)⁻¹ + c*C t*(-(d*(-(S t*C t*f)))/(V t)^2) = _
    field_simp [dv0]
    dsimp only [V]
    linear_combination -c*d*S t*hcSq - S t^2*hcd
  have rs₁ := (hs.and (hV.and hXY)).mono fun v ⟨hv,hvv,h1,_⟩ =>
    (show SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) (1-w v^2) by
      rw [(fac v hv hvv).1]; exact ⟨⟨intValue?_two_complex,.inl (double_mem_slitPlane h1)⟩,Complex.slitPlane_ne_zero (double_mem_slitPlane h1)⟩)
  have rs₂ := (hs.and (hV.and hXY)).mono fun v ⟨hv,hvv,_,h2⟩ =>
    (show SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) (1-m*w v^2) by
      rw [(fac v hv hvv).2]; exact ⟨⟨intValue?_two_complex,.inl (double_mem_slitPlane h2)⟩,Complex.slitPlane_ne_zero (double_mem_slitPlane h2)⟩)
  obtain ⟨hAmp,hDom,hD⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticE_of_arcsin rs₁ rs₂ dw
  let A := fun v => ComplexFunctions.sqrt (U v)
  let B := fun v => ComplexFunctions.sqrt (X v)
  let D := fun v => ComplexFunctions.sqrt (Y v)
  let P := fun v => -A v*B v*(d*f*D v)⁻¹
  have hD0 : D t ≠ 0 := complex_sqrt_ne_zero hXY.self_of_nhds.2
  have hB0 : B t ≠ 0 := complex_sqrt_ne_zero hXY.self_of_nhds.1
  have hP0 : P t ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (complex_sqrt_ne_zero hU.self_of_nhds)) hB0)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero hd hf) hD0))
  have dP : DifferentiableAt ℂ P t := by
    have dA := complex_sqrt_differentiable hU.self_of_nhds dU
    have dX : DifferentiableAt ℂ X t := (dV.differentiableAt.inv dv0).const_mul c
    have dY : DifferentiableAt ℂ Y t := (dU.const_mul (c*d)).fun_mul ((dV.differentiableAt.inv dv0).const_mul N⁻¹)
    have dB := complex_sqrt_differentiable hXY.self_of_nhds.1 dX
    have dD := complex_sqrt_differentiable hXY.self_of_nhds.2 dY
    exact (dA.fun_neg.fun_mul dB).fun_mul ((dD.const_mul _).inv (mul_ne_zero (mul_ne_zero hd hf) hD0))
  have hP2 : ∀ᶠ v in 𝓝 t, P v^2 = N*(d^3*f^2)⁻¹ := by
    filter_upwards [hXY,hU,hV] with v hv hu hVv
    have hA2 : A v^2 = U v := by simp [A,ComplexFunctions.sqrt]
    have hB2 : B v^2 = X v := by simp [B,ComplexFunctions.sqrt]
    have hD2 : D v^2 = Y v := by simp [D,ComplexFunctions.sqrt]
    simp only [P,mul_pow,inv_pow,neg_sq,hA2,hB2,hD2,X,Y]
    have hu0 := Complex.slitPlane_ne_zero hu
    generalize U v = u, V v = z at hu0 hVv ⊢
    field_simp [hd,hf,hN,hc,hu0,hVv]
  have hmain := hasDerivAt_mul_of_sq_eventually_const dP hP2 hP0 hD
  refine ⟨?_,?_⟩
  · repeat' apply And.intro
    all_goals try first | exact hs | exact hDom | exact hAmp | exact .inl hN | exact hV.mono (fun _ hv => .inl hv) |
      exact hU.mono (fun _ hv => .inl hv) | exact hXY.mono (fun _ hv => .inl hv.1) |
      exact hXY.mono (fun _ hv => .inl (by simpa only [Y,mul_comm (N⁻¹)] using hv.2))
    · exact hV.mono (fun v hv => .inl ⟨hN,hv⟩)
    · refine hXY.mono fun v hv => .inl ⟨⟨hd,hf⟩, ?_⟩
      simpa only [Y,mul_comm (N⁻¹)] using complex_sqrt_ne_zero hv.2
  · refine (hmain.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · change _ = P v * complexEllipticE (ComplexFunctions.arcsin (w v)) m
      simp only [P,A,B,D,w,m,X,Y,U,V,S,C,N,mul_inv]
      rw [mul_comm ((b*c+a*d)⁻¹) ((c+d*ComplexFunctions.csc (e+f*v))⁻¹)]
      ring
    · change P t * (ComplexFunctions.sqrt (1-m*w t^2) * ((ComplexFunctions.sqrt (1-w t^2))⁻¹ *
        (-(d*f*S t*(V t)⁻¹)))) = S t*A t*(V t)⁻¹
      obtain ⟨eq1,eq2⟩ := fac t hs.self_of_nhds dv0
      rw [eq1,eq2,sqrt_double,sqrt_double]
      change P t * ((ComplexFunctions.sqrt 2*D t)*((ComplexFunctions.sqrt 2*B t)⁻¹ * _)) = _
      have h2 : ComplexFunctions.sqrt 2 ≠ 0 := complex_sqrt_ne_zero (Or.inl (by norm_num))
      dsimp only [P]
      field_simp [h2,hB0,hD0,hd,hf,dv0]

end OSR.Rubi
