module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules029To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRootFactors
import OSR.Toolkit.ThreeHalfPower
import OSR.Toolkit.ThreeHalves

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def weightedSineRootEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def weightedSineRootEllipticRatioCut (positive : Bool) : Expr :=
  let k := Expr.app1 .csc weightedSineRootEllipticArgument
  let a := Expr.var "c"
  let b := Expr.var "d"
  if positive then .app2 .div (.app2 .mul a (.app2 .sub (.int 1) k)) (.app2 .add a b)
  else .app2 .div (.app2 .mul a (.app2 .add (.int 1) k)) (.app2 .sub a b)

/-- The printed elliptic F primitive, off the pullbacks of its two varying square-root cuts. -/
def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm with
    id := "integration.rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts"
    offCutComplex := [weightedSineRootEllipticRatioCut true, weightedSineRootEllipticRatioCut false] }

noncomputable def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.heads

private theorem weighted_sine_root_elliptic_ratio_branch_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    K.pow_two, K.pow_neg_one, intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "c" = a, hb : env "d" = b, hd : env "b" = d, he : env "e" = e,
    hf : env "f" = f at *
  obtain ⟨hab, _, _, _, _, hf0, hd0, ha0, _⟩ := hc
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e+f*v) ≠ 0 := hF.1.1.mono fun v hv =>
    right_ne_zero_of_mul (K.ne_zero _ _ (hv.resolve_left fun ⟨j,h,_⟩ => three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h)))
  have hk := cosecant_hasNonzeroDerivativeNear hf0 hs
  simp only [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨hs.mono fun v hv => ?_, ((hk.const_mul (neg_ne_zero.2 (mul_ne_zero ha0 (inv_ne_zero hp)))).const_add (a*(a+b)⁻¹)).congr fun v => ?_⟩
    · simp [weightedSineRootEllipticRatioCut, weightedSineRootEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,he,hf,hv,hp]
    · simp [weightedSineRootEllipticRatioCut, weightedSineRootEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,he,hf,div_eq_mul_inv]; ring
  · refine ⟨hs.mono fun v hv => ?_, ((hk.const_mul (mul_ne_zero ha0 (inv_ne_zero hm))).const_add (a*(a + -b)⁻¹)).congr fun v => ?_⟩
    · simp [weightedSineRootEllipticRatioCut, weightedSineRootEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,he,hf,hv,hm,sub_eq_add_neg]
    · simp [weightedSineRootEllipticRatioCut, weightedSineRootEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,he,hf,div_eq_mul_inv,sub_eq_add_neg]; ring

/-- Rubi's elliptic E formula over ℂ, using the principal value of the constant root.
At `c = 2, d = b = f = A = B = 1, e = i, x = 0` both cut radicands have positive real part. -/
theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_sine_root_elliptic_ratio_branch_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAwayFromBranchCuts,
    rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, weightedSineRootEllipticRatioCut, weightedSineRootEllipticArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg] at hc hF hC ⊢
  generalize env "A" = M, env "B" = M', env "c" = a, env "d" = b, env "b" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hM, hpos, hM0, _, hf, hd, ha, _⟩ := hc
  subst M'
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hq : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  let u := fun v => e+f*v
  let k := fun v => Complex.sin (u v)
  let A := fun v => a+b*k v
  let B := fun v => d*k v
  let C := fun v => Complex.cos (u v)
  let R₀ := (a+b)*d⁻¹
  let r := ComplexFunctions.sqrt R₀
  let m := (-b + -a)*(a + -b)⁻¹
  let W := fun v => A v * (B v)⁻¹ * R₀⁻¹
  let w := fun v => ComplexFunctions.sqrt (A v) * (ComplexFunctions.sqrt (B v))⁻¹ * r⁻¹
  let Q := -2 * M * (a + -b) * (f*d*a^2)⁻¹ * r
  let P := fun v => Q * Complex.tan (u v)
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hr0 : R₀ ≠ 0 := mul_ne_zero hp (inv_ne_zero hd)
  have hR : R₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl (by simpa [R₀, Complex.mul_re, Complex.inv_re, Complex.inv_im, div_eq_mul_inv, sub_eq_add_neg] using hpos.2.2))
  have hr := complex_sqrt_ne_zero hR
  have hB := hF.1.1.mono fun v hv => hv.resolve_left fun ⟨j,h,_⟩ =>
    three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h)
  have hAB : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := by
    filter_upwards [hB,hF.1.2,hF.2] with v hb ha hab'
    have hnz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hab'.imp_left fun h => mul_ne_zero h.1 h.2)
    have h := pow_three_halves_eq_mul_root_of_powDefined L hb
    exact ⟨mem_slitPlane_of_sqrt_ne_zero ha (right_ne_zero_of_mul hnz),
      mem_slitPlane_of_sqrt_ne_zero h.1.2 h.2.2.1⟩
  have ha0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.1
  have hb0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.2
  have hsA := complex_sqrt_ne_zero hAB.self_of_nhds.1
  have hsB := complex_sqrt_ne_zero hAB.self_of_nhds.2
  have hw (v : ℂ) : w v ^ 2 = W v := by simp [w,W,r,mul_pow,inv_pow,sq]
  have h₁ (v : ℂ) (hk : k v ≠ 0) : a*(1 + -(k v)⁻¹)*(a+b)⁻¹ = 1 - W v := by
    dsimp only [W,R₀,A,B]; field_simp [hd]; ring
  have h₂ (v : ℂ) (hk : k v ≠ 0) : a*(1 + (k v)⁻¹)*(a + -b)⁻¹ = 1 - m*W v := by
    dsimp only [W,R₀,A,B,m]; field_simp [hd]; ring
  have cuts : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2,hAB] with v h1 h2 h3
    have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h3.2)
    exact ⟨h₁ v hk ▸ (by simpa only [k,u,ComplexFunctions.csc,one_div] using h1),
      h₂ v hk ▸ (by simpa only [k,u,ComplexFunctions.csc,one_div] using h2)⟩
  have hcos : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by
    filter_upwards [cuts,hAB] with v hv hv' hc
    have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv'.2)
    have hsq : k v ^ 2 = 1 := by simpa [C,k,hc] using Complex.sin_sq_add_cos_sq (u v)
    apply mul_ne_zero (Complex.slitPlane_ne_zero hv.1) (Complex.slitPlane_ne_zero hv.2)
    rw [← h₁ v hk, ← h₂ v hk]
    field_simp
    linear_combination a^2 * hsq
  have ht : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add e
  have dk : HasDerivAt k (C t*f) t := by simpa only [Function.comp_def, k, C] using (Complex.hasDerivAt_sin _).comp t ht
  have da := (dk.const_mul b).const_add a
  have db := dk.const_mul d
  have dc : DifferentiableAt ℂ C t := Complex.differentiableAt_cos.comp t ht.differentiableAt
  have dw : DifferentiableAt ℂ w t :=
    (((complex_sqrt_differentiable hAB.self_of_nhds.1 da.differentiableAt).fun_mul
      ((complex_sqrt_differentiable hAB.self_of_nhds.2 db.differentiableAt).inv hsB))).mul_const _
  have dTan := (Complex.differentiableAt_tan.2 hcos.self_of_nhds).comp t ht.differentiableAt
  have dP : DifferentiableAt ℂ P t := dTan.const_mul Q
  have dW : HasDerivAt W (-(a*d)*(C t*f)*((B t)^2)⁻¹*R₀⁻¹) t := by
    refine ((da.fun_mul (db.fun_inv hb0)).mul_const _).congr_deriv ?_
    change (b * (C t*f) * (B t)⁻¹ + A t * (-(d*(C t*f))/(B t)^2))*R₀⁻¹ = _
    field_simp [hb0,hr0]
    dsimp only [A,B]; ring
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v)) = -Q^2*a^2*((a+b)*(a + -b))⁻¹ := by
    filter_upwards [cuts,hAB,hcos] with v hv hh hc
    refine ⟨hv.1,hv.2,?_⟩
    have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hh.2)
    rw [← h₁ v hk, ← h₂ v hk]
    simp only [P,Complex.tan_eq_sin_div_cos,show Complex.sin (u v) = k v from rfl,
      show Complex.cos (u v) = C v from rfl]
    generalize Q = q
    field_simp [ha,hk,hc,hp,hq]
    have h := Complex.sin_sq_add_cos_sq (u v)
    change k v ^ 2 + C v ^ 2 = 1 at h
    linear_combination q^2 * h
  have hTan : ∀ᶠ v in 𝓝 t, Complex.tan (u v) ≠ 0 := by
    filter_upwards [hAB,hcos] with v hv hc
    rw [Complex.tan_eq_sin_div_cos]
    exact div_ne_zero (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)) hc
  have hQ : Q ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hM0) hq)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero hf hd) (pow_ne_zero 2 ha)))) hr
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_e_with_root_factors E dP
    (mul_ne_zero hQ hTan.self_of_nhds)
    dw (mul_ne_zero (mul_ne_zero hsA (inv_ne_zero hsB)) (inv_ne_zero hr)) hw dW hconst
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hdom | exact .inl hp | exact .inl hd | exact .inl hq | exact .inl hR | exact .inl hr |
      exact .inl ⟨⟨hf,hd⟩,ha⟩ | exact hcos |
      exact hAB.mono (fun _ hv => .inl hv.1) | exact hAB.mono (fun _ hv => .inl hv.2) |
      exact hAB.mono (fun _ hv => .inl (complex_sqrt_ne_zero hv.2)) |
      exact hAB.mono (fun _ hv => right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)) |
      exact hC.1.mono (fun v hv => .inl hv) | exact hC.2.mono (fun v hv => .inl hv) |
      exact cuts.mono (fun v hv => by change 1-w v^2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (hAB.mono fun v hv => ?_)
    · have hb := (pow_three_halves_eq_mul_root_of_powDefined L hB.self_of_nhds).2.2.2
      change (B t) ^ (3 * 2⁻¹ : ℂ) = B t * ComplexFunctions.sqrt (B t) at hb
      change P t * ((-(a*d)*(C t*f)*((B t)^2)⁻¹*R₀⁻¹)/(2*w t)) * (1-m*W t) =
        (M+M*k t)*((ComplexFunctions.sqrt (A t))⁻¹*((B t) ^ (3 * 2⁻¹ : ℂ))⁻¹)
      have hk := right_ne_zero_of_mul hb0
      rw [hb, ← h₂ t hk]
      dsimp only [P,Q,w]
      simp only [Complex.tan_eq_sin_div_cos, show Complex.sin (u t) = k t from rfl, show Complex.cos (u t) = C t from rfl]
      field_simp [hf,ha,hr,hr0,hcos.self_of_nhds,hb0,hsA,hsB,hk,hq,hd]
      rw [← show r^2 = R₀ from sq _]
      dsimp only [B,R₀]; field_simp [hd]
      simp only [sq]; ring
    · dsimp only
      have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)
      rw [← h₁ v hk, ← h₂ v hk]
      dsimp only [P,Q,w,r,R₀,m,A,B,k,u,C]
      simp only [mul_inv,ComplexFunctions.csc]; ring_nf

end OSR.Rubi
