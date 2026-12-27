module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules004To005
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def conjugateSineFirstRadicand : Expr := (.app2 .mul (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
def conjugateSineSecondRadicand : Expr := (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))

/-- The printed elliptic E primitive, off its two varying square-root cuts. -/
def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm with
    id := "integration.rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts"
    offCutComplex := [conjugateSineFirstRadicand,conjugateSineSecondRadicand] }

def rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [ellipticE]

private theorem double_mem_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : 2*z ∈ Complex.slitPlane := by
  rcases h with h | h
  · left; simpa using mul_pos (by norm_num : (0:ℝ)<2) h
  · right; simpa using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h

private theorem sqrt_double (z : ℂ) : ComplexFunctions.sqrt (2*z) = ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt z := by
  simp only [ComplexFunctions.sqrt,one_div]
  apply Complex.mul_cpow
  simpa [Complex.arg_ofReal_of_nonneg] using Complex.arg_mem_Ioc z

private theorem conjugate_sine_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF r hr => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts,rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex,intValue?_neg_one_complex] at hc hF
  generalize ha' : env "a" = a, hb' : env "b" = b, hc' : env "c" = c, hd' : env "d" = d, hg' : env "g" = g,
    he' : env "e" = e, hf' : env "f" = f at *
  obtain ⟨hn,hab,hcd,_,_,hf,hg,hc,hd⟩ := hc
  have hplus : a*c+b*d ≠ 0 := by
    intro h
    apply hab
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination (a*c-b*d)*h - b^2*hcd
  have hv := hF.2.2.mono fun v hv => by
    have hh := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.imp_left (fun h => mul_ne_zero h.1 h.2))
    exact right_ne_zero_of_mul hh
  have hk := sine_hasNonzeroDerivativeNear (e := e) hf t
  simp only [rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨hv.mono (fun v hvv => ?_), (((hk.ratio (α := 0) (β := d)
      (by simpa using mul_ne_zero hd hc) hv)).congr fun v => ?_)⟩
    · simp [conjugateSineFirstRadicand,DefinedWithPowers,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hvv,hc',hd',he',hf',intValue?_neg_one_complex]
    · simp [conjugateSineFirstRadicand,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hc',hd',he',hf']
  · refine ⟨hv.mono (fun v hvv => ?_), (((hk.ratio (α := a) (β := b) hn hv).const_mul
      (mul_ne_zero (pow_ne_zero 2 hc) (inv_ne_zero hplus))).congr fun v => ?_)⟩
    · simp [conjugateSineSecondRadicand,DefinedWithPowers,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,hvv,ha',hb',hc',hd',he',hf',hplus,intValue?_neg_one_complex,intValue?_two_complex]
    · simp [conjugateSineSecondRadicand,evalWithPowers,K.pow_neg_one,
        FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,ha',hb',hc',hd',he',hf',mul_inv,K.pow_two]; ring

set_option maxHeartbeats 800000 in
/-- RUBI 4.1.2.3 #5 over ℂ. At `a = 3, b = c = d = f = g = 1, e = π/6, x = 0`, the two cut radicands are `1/3` and `7/12`. -/
theorem rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R,rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => conjugate_sine_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R,rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormAwayFromBranchCuts,rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm,conjugateSineFirstRadicand,conjugateSineSecondRadicand,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,K.pow_two,K.pow_neg_one,he,hd,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.complex,intValue?_two_complex,intValue?_neg_one_complex,mul_inv] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨hn,hab,hcd,_,_,hf,hg,hc,hd⟩ := hc
  let N := a*c+b*d
  let S := fun v => Complex.sin (e+f*v)
  let C := fun v => Complex.cos (e+f*v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let w := fun v => c*C v*(V v)⁻¹
  let Q := b*c+a*d
  let m := (b*c + -(a*d))*Q⁻¹
  let X := fun v => d*S v*(V v)⁻¹
  let Y := fun v => c^2*U v*(N⁻¹*(V v)⁻¹)
  have hN : N ≠ 0 := by
    intro h
    apply hab
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    dsimp only [N] at h
    linear_combination (a*c-b*d)*h - b^2*hcd
  have hcQ : c*N = d*Q := by dsimp only [N,Q]; linear_combination a*hcd
  have hQ : Q ≠ 0 := fun h => mul_ne_zero hc hN (by rw [hcQ,h,mul_zero])
  let G := fun v => ComplexFunctions.sqrt (g*S v)
  have hV : ∀ᶠ v in 𝓝 t, V v ≠ 0 := hF.2.2.mono fun _ hv =>
    right_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.imp_left (fun h => mul_ne_zero h.1 h.2)))
  have hG : ∀ᶠ v in 𝓝 t, g*S v ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1,hF.2.2] with v hx hv
    exact mem_slitPlane_of_sqrt_ne_zero (hx.imp_right (fun h => by rcases h with h | h <;> simp [S,h]))
      (left_ne_zero_of_mul (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.imp_left (fun h => mul_ne_zero h.1 h.2))))
  have hXY : ∀ᶠ v in 𝓝 t, X v ∈ Complex.slitPlane ∧ Y v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2] with v h1 h2
    exact ⟨h1, by simpa only [Y,mul_comm (N⁻¹) ((V v)⁻¹)] using h2⟩
  have hU : ∀ᶠ v in 𝓝 t, U v ∈ Complex.slitPlane := by
    filter_upwards [hF.1,hXY] with v hv h
    refine hv.resolve_right fun h0 => Complex.slitPlane_ne_zero h.2 ?_
    change U v = 0 at h0
    simp only [Y,h0,mul_zero,zero_mul]
  have fac (v : ℂ) (hVv : V v ≠ 0) : 1-w v^2 = 2*X v ∧ 1-m*w v^2 = 2*Y v := by
    have h := Complex.sin_sq_add_cos_sq (e+f*v)
    change S v^2 + C v^2 = 1 at h
    constructor
    · dsimp only [w,X]
      field_simp [hVv]
      dsimp only [V]
      linear_combination -c^2*h + (S v)^2*hcd
    · dsimp only [m,w,Y]
      field_simp [hVv,hN,hQ]
      dsimp only [N,Q,U,V]
      linear_combination -(a*c+b*d)*(b*c-a*d)*c^2*h +
        (-2*b*c*a*d*S v - 2*b*c^2*a + b*a*(c^2-d^2)*S v^2 - b^2*c*d*S v^2 -
          2*b^2*c^2*S v - a^2*c*d*S v^2)*hcd
  have ht : HasDerivAt (fun v => e+f*v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hS : HasDerivAt S (C t*f) t := ht.csin
  have hcSq := Complex.sin_sq_add_cos_sq (e+f*t)
  change S t^2 + C t^2 = 1 at hcSq
  have hCos : HasDerivAt C (-(S t*f)) t := ht.ccos.congr_deriv (by ring)
  have dU := ((hS.const_mul b).const_add a).differentiableAt
  have dV := (hS.const_mul d).const_add c
  have dv0 := hV.self_of_nhds
  have dw : HasDerivAt w (-(d*f*(V t)⁻¹)) t := by
    refine ((hCos.const_mul c).fun_mul (dV.fun_inv dv0)).congr_deriv ?_
    change c*(-(S t*f))*(V t)⁻¹ + c*C t*(-(d*(C t*f))/(V t)^2) = _
    field_simp [dv0]
    dsimp only [V]
    linear_combination -c*d*hcSq - S t*hcd
  have rs₁ := (hV.and hXY).mono fun v ⟨hvv,h1,_⟩ =>
    (show SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) (1-w v^2) by
      rw [(fac v hvv).1]; exact ⟨⟨intValue?_two_complex,.inl (double_mem_slitPlane h1)⟩,Complex.slitPlane_ne_zero (double_mem_slitPlane h1)⟩)
  have rs₂ := (hV.and hXY).mono fun v ⟨hvv,_,h2⟩ =>
    (show SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) (1-m*w v^2) by
      rw [(fac v hvv).2]; exact ⟨⟨intValue?_two_complex,.inl (double_mem_slitPlane h2)⟩,Complex.slitPlane_ne_zero (double_mem_slitPlane h2)⟩)
  obtain ⟨hAmp,hDom,hD⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticE_of_arcsin rs₁ rs₂ dw
  let A := fun v => ComplexFunctions.sqrt (U v)
  let B := fun v => ComplexFunctions.sqrt (X v)
  let D := fun v => ComplexFunctions.sqrt (Y v)
  let P := fun v => -A v*B v*(d*f*G v*D v)⁻¹
  have hG0 : G t ≠ 0 := complex_sqrt_ne_zero hG.self_of_nhds
  have hD0 : D t ≠ 0 := complex_sqrt_ne_zero hXY.self_of_nhds.2
  have hB0 : B t ≠ 0 := complex_sqrt_ne_zero hXY.self_of_nhds.1
  have hP0 : P t ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (complex_sqrt_ne_zero hU.self_of_nhds)) hB0)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hf) hG0) hD0))
  have dP : DifferentiableAt ℂ P t := by
    have dA := complex_sqrt_differentiable hU.self_of_nhds dU
    have dX : DifferentiableAt ℂ X t := (hS.differentiableAt.const_mul d).fun_mul (dV.differentiableAt.inv dv0)
    have dY : DifferentiableAt ℂ Y t := (dU.const_mul (c^2)).fun_mul ((dV.differentiableAt.inv dv0).const_mul N⁻¹)
    have dB := complex_sqrt_differentiable hXY.self_of_nhds.1 dX
    have dD := complex_sqrt_differentiable hXY.self_of_nhds.2 dY
    have dG := complex_sqrt_differentiable (u := fun v => g*S v) hG.self_of_nhds (hS.differentiableAt.const_mul g)
    exact (dA.fun_neg.fun_mul dB).fun_mul (((dG.const_mul _).fun_mul dD).inv (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hf) hG0) hD0))
  have hP2 : ∀ᶠ v in 𝓝 t, P v^2 = N*(c^2*d*f^2*g)⁻¹ := by
    filter_upwards [hXY,hU,hV,hG] with v hv hu hVv hgV
    have hA2 : A v^2 = U v := by simp [A,ComplexFunctions.sqrt]
    have hB2 : B v^2 = X v := by simp [B,ComplexFunctions.sqrt]
    have hD2 : D v^2 = Y v := by simp [D,ComplexFunctions.sqrt]
    have hG2 : G v^2 = g*S v := by simp [G,ComplexFunctions.sqrt]
    simp only [P,mul_pow,inv_pow,neg_sq,hA2,hB2,hD2,hG2,X,Y]
    have hu0 := Complex.slitPlane_ne_zero hu
    generalize U v = u, V v = z at hu0 hVv ⊢
    have hS0 : S v ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hgV)
    generalize S v = y at hS0 ⊢
    field_simp [hd,hf,hN,hc,hg,hu0,hVv,hS0]
  have hmain := hasDerivAt_mul_of_sq_eventually_const dP hP2 hP0 hD
  refine ⟨?_,?_⟩
  · repeat' apply And.intro
    all_goals try first | exact hDom | exact hAmp | exact hV.mono (fun _ hv => .inl hv) |
      exact hU.mono (fun _ hv => .inl hv) | exact hXY.mono (fun _ hv => .inl hv.1) |
      exact hXY.mono (fun _ hv => .inl (by simpa only [Y,mul_comm (N⁻¹)] using hv.2))
    · exact hG.mono (fun _ hv => .inl hv)
    · exact hV.mono (fun _ hv => .inl ⟨hN,hv⟩)
    · refine (hXY.and hG).mono fun _ hv => .inl ⟨⟨⟨hd,hf⟩,complex_sqrt_ne_zero hv.2⟩,?_⟩
      simpa only [Y,mul_comm (N⁻¹)] using complex_sqrt_ne_zero hv.1.2
    · exact .inl hQ
  · refine (hmain.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · change _ = P v * complexEllipticE (ComplexFunctions.arcsin (w v)) m
      simp only [P,A,B,D,G,w,m,X,Y,U,V,S,C,N,Q,mul_inv]
      rw [mul_comm ((a*c+b*d)⁻¹) ((c+d*Complex.sin (e+f*v))⁻¹)]
      ring
    · change P t * (ComplexFunctions.sqrt (1-m*w t^2) * ((ComplexFunctions.sqrt (1-w t^2))⁻¹ *
        (-(d*f*(V t)⁻¹)))) = A t*((V t)⁻¹*(G t)⁻¹)
      obtain ⟨eq1,eq2⟩ := fac t dv0
      rw [eq1,eq2,sqrt_double,sqrt_double]
      change P t * ((ComplexFunctions.sqrt 2*D t)*((ComplexFunctions.sqrt 2*B t)⁻¹ * _)) = _
      have h2 : ComplexFunctions.sqrt 2 ≠ 0 := complex_sqrt_ne_zero (Or.inl (by norm_num))
      dsimp only [P]
      field_simp [h2,hB0,hD0,hG0,hd,hf,dv0]

end OSR.Rubi
