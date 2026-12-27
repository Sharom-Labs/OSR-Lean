module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexTrigRadicand
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def cosecantRootLogArgument : Expr := (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression
    (-1)))) (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))

/-- The printed logarithmic closed form over ℂ, off the logarithm's pullback cut. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts"
    offCutComplex := [cosecantRootLogArgument] }

/-- The logarithmic primitive uses only built-in operations. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem cosecant_root_log_cut_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF u hu => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts,
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
    Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_neg_one,K.pow_two,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex] at hc hF
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c, hd' : env "d" = d,
    he' : env "e" = e, hf' : env "f" = f at *
  obtain ⟨_,_,hf,_,_,ha,hb⟩ := hc
  have hs := hF.1.1
  have hk := cosecant_hasNonzeroDerivativeNear (e := e) hf hs
  simp only [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts,
    List.mem_singleton] at hu
  subst u
  refine ⟨hs.mono fun v hv => ?_, ((hk.const_mul (c := b*a⁻¹)
    (mul_ne_zero hb (inv_ne_zero ha))).const_add 1).congr fun v => ?_⟩
  · simp [cosecantRootLogArgument,Toolkit.productExpression,Toolkit.sumExpression,powerExpression,integerExpression,variableExpression,
      DefinedWithPowers,evalWithPowers,K.pow_neg_one,FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,
      ha',hb',he',hf',ha,hv,intValue?_neg_one_complex]
  · simp [cosecantRootLogArgument,Toolkit.productExpression,Toolkit.sumExpression,powerExpression,integerExpression,variableExpression,
      evalWithPowers,K.pow_neg_one,FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,ha',hb',he',hf']

/-- Rubi's printed logarithmic formula; for instance `a = b = d = f = 1, c = -1, e = π/6, x = 0`. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R,rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts.heads]) (fun E _ => cosecant_root_log_cut_thin E) fun E _ env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [R,rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts,
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,cosecantRootLogArgument,
    Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex,intValue?_neg_one_complex] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hcross,hsq,hf,hc,hd,ha,hb⟩ := hc
  let S := fun v => ComplexFunctions.csc (e+f*v)
  let C := fun v => Complex.cot (e+f*v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let A := fun v => ComplexFunctions.sqrt (U v)
  let B := fun v => ComplexFunctions.sqrt (V v)
  let Y := fun v => 1+b*a⁻¹*S v
  have hs := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, U v ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.2,hF.2.2] with v hP h0
    exact mem_slitPlane_of_sqrt_ne_zero hP (K.ne_zero_of_ne_zero_or_powDefined_neg_one h0)
  have hV : ∀ᶠ v in 𝓝 t, V v ∈ Complex.slitPlane := by
    filter_upwards [hs.eventually_nhds,hF.1.2.eventually_nhds] with v hv hr
    apply mem_slitPlane_of_sqrt_ne_zero hr.self_of_nhds
    intro hzero
    have hv0 := hv.self_of_nhds
    have hSin : AnalyticAt ℂ (fun w => Complex.sin (e+f*w)) v := Complex.analyticAt_sin.comp (by fun_prop)
    have hFn : AnalyticAt ℂ V v := analyticAt_const.add (analyticAt_const.mul (by simpa [S,ComplexFunctions.csc,one_div,Pi.inv_def] using hSin.inv hv0))
    have hR : ∀ᶠ w in 𝓝 v, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (V w) 2 := hr.mono fun _ hw => by
      change intValue? (2 : ℂ) = some 2 ∧ _
      exact ⟨intValue?_two_complex,hw⟩
    have hn := complex_radicand_ne_zero_of_defined_near E hFn (fun h => by
      refine sine_affine_not_locally_constant (e := e) hf (h.mono fun w hw => ?_)
      have hw' : c+d*(Complex.sin (e+f*w))⁻¹ = c+d*(Complex.sin (e+f*v))⁻¹ := by
        simpa [V,S,ComplexFunctions.csc,one_div] using hw
      exact inv_injective (mul_left_cancel₀ hd (add_left_cancel hw'))) hR
    exact hn (by simpa [B,V,ComplexFunctions.sqrt] using hzero)
  have hAb : A t ≠ 0 := complex_sqrt_ne_zero hU.self_of_nhds
  have hBb : B t ≠ 0 := complex_sqrt_ne_zero hV.self_of_nhds
  have hbd : b*d = -(a*c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * hcross + c * hsq
  have hp (v : ℂ) (hv : Complex.sin (e+f*v) ≠ 0) : U v * V v = -(a*c) * C v^2 := by
    have hh := neg_cot_sq_eq_one_sub_csc_sq hv
    change -C v^2 = 1-S v^2 at hh
    dsimp only [U,V]
    linear_combination S v * hcross + S v^2*hbd - a*c*hh
  have hS : HasDerivAt S (-(S t*C t*f)) t := by
    refine (cosecant_deriv hs.self_of_nhds).congr_deriv ?_
    simp [S,C,ComplexFunctions.csc,Complex.cot_eq_cos_div_sin,div_eq_mul_inv,inv_pow]
    ring
  have hCdiff : DifferentiableAt ℂ C t := by
    simp only [C,Complex.cot_eq_cos_div_sin]
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hs.self_of_nhds
  let K₀ := fun v => a*c*C v*(b*f*A v*B v)⁻¹
  have hK₀ : DifferentiableAt ℂ K₀ t := by
    have dA := complex_sqrt_differentiable hU.self_of_nhds ((hS.const_mul b).const_add a).differentiableAt
    have dB := complex_sqrt_differentiable hV.self_of_nhds ((hS.const_mul d).const_add c).differentiableAt
    exact (hCdiff.const_mul _).fun_mul ((((dA.const_mul _).fun_mul dB).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) hAb) hBb)))
  have hKsq : ∀ᶠ v in 𝓝 t, K₀ v^2 = -(a*c)*(b*f)^(-2 : ℤ) := by
    filter_upwards [hs,hU,hV] with v hv hUv hVv
    have hA2 : A v^2 = U v := by simp [A,ComplexFunctions.sqrt]
    have hB2 : B v^2 = V v := by simp [B,ComplexFunctions.sqrt]
    have hA0 := complex_sqrt_ne_zero hUv
    have hB0 := complex_sqrt_ne_zero hVv
    simp only [K₀,mul_pow,inv_pow,hA2,hB2,zpow_neg,zpow_ofNat]
    have hUv0 := Complex.slitPlane_ne_zero hUv
    have hVv0 := Complex.slitPlane_ne_zero hVv
    generalize hu : U v = u, hw : V v = w at hUv0 hVv0 ⊢
    have hh : u*w = -(a*c)*C v^2 := by rw [← hu, ← hw]; exact hp v hv
    field_simp [hb,hf,hUv0,hVv0]
    linear_combination hh
  have hp0 := hp t hs.self_of_nhds
  have hc0 : C t ≠ 0 := fun h => mul_ne_zero (Complex.slitPlane_ne_zero hU.self_of_nhds)
    (Complex.slitPlane_ne_zero hV.self_of_nhds) (by simpa [h] using hp0)
  have hK0 : K₀ t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) hc0)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) hAb) hBb))
  have yd := (hS.const_mul (b*a⁻¹)).const_add 1
  have hLn := (Complex.hasDerivAt_log hC.self_of_nhds).comp t yd
  have hD := hasDerivAt_mul_of_sq_eventually_const hK₀ hKsq hK0 hLn
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hs | exact .inl ha | exact hC.mono (fun _ h => Complex.slitPlane_ne_zero h) |
      exact hU.mono (fun _ h => .inl h) | exact hV.mono (fun _ h => .inl h) |
      exact (hU.and hV).mono (fun _ h => .inl ⟨⟨⟨hb,hf⟩,complex_sqrt_ne_zero h.1⟩,complex_sqrt_ne_zero h.2⟩)
  · refine (hD.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · change _ = K₀ v * Complex.log (Y v)
      simp only [K₀,Y,C,A,B,U,V,S,mul_inv]
      ring
    · change K₀ t * ((Y t)⁻¹*(b*a⁻¹*(-(S t*C t*f)))) = S t * B t * (A t)⁻¹
      have hYa : Y t*a = U t := by dsimp only [Y,U]; field_simp [ha]
      have hY0 : Y t ≠ 0 := Complex.slitPlane_ne_zero hC.self_of_nhds
      have hB2 : B t^2 = V t := by simp [B,ComplexFunctions.sqrt]
      dsimp only [K₀]
      generalize A t = l, B t = r, Y t = y, U t = u, V t = v at hAb hBb hYa hY0 hB2 hp0 ⊢
      field_simp [ha,hb,hf,hAb,hBb,hY0]
      have heq : y * a * v = -(a*c) * C t^2 := by rw [hYa]; exact hp0
      apply mul_left_cancel₀ ha
      linear_combination -S t*heq - S t*y*a*hB2

end OSR.Rubi
