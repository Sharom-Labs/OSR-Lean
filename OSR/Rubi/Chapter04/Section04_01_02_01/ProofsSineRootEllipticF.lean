module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRootFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def sineRootEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def sineRootEllipticRatioCut (positive : Bool) : Expr :=
  let k := Expr.app1 .csc sineRootEllipticArgument
  let a := Expr.var "a"
  let b := Expr.var "b"
  if positive then .app2 .div (.app2 .mul a (.app2 .sub (.int 1) k)) (.app2 .add a b)
  else .app2 .div (.app2 .mul a (.app2 .add (.int 1) k)) (.app2 .sub a b)

/-- The printed elliptic F primitive, off the pullbacks of its two varying square-root cuts. -/
def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
    id := "integration.rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (.app1 .exp (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.var "d") (.int (-1))))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1)))) (.pow (.app1 .exp (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.var "d") (.int (-1))))) (.pow (.int 2) (.int (-1))))) (.int (-1))))), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.var "b"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
    offCutComplex := [sineRootEllipticRatioCut true, sineRootEllipticRatioCut false] }

noncomputable def rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm.heads

private theorem sine_root_elliptic_ratio_branch_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    K.pow_two, intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "a" = a, hb : env "b" = b, hd : env "d" = d, he : env "e" = e,
    hf : env "f" = f at *
  obtain ⟨hab, _, ha0, _, hf0, _⟩ := hc
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e+f*v) ≠ 0 := hF.2.mono fun v hv hx => by
    apply K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.imp_left fun h => mul_ne_zero h.1 h.2)
    simp [hx,ComplexFunctions.sqrt]
  have hk := cosecant_hasNonzeroDerivativeNear hf0 hs
  simp only [rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨hs.mono fun v hv => ?_, ((hk.const_mul (neg_ne_zero.2 (mul_ne_zero ha0 (inv_ne_zero hp)))).const_add (a*(a+b)⁻¹)).congr fun v => ?_⟩
    · simp [sineRootEllipticRatioCut, sineRootEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,he,hf,hv,hp]
    · simp [sineRootEllipticRatioCut, sineRootEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,he,hf,div_eq_mul_inv]; ring
  · refine ⟨hs.mono fun v hv => ?_, ((hk.const_mul (mul_ne_zero ha0 (inv_ne_zero hm))).const_add (a*(a + -b)⁻¹)).congr fun v => ?_⟩
    · simp [sineRootEllipticRatioCut, sineRootEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,he,hf,hv,hm,sub_eq_add_neg]
    · simp [sineRootEllipticRatioCut, sineRootEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,he,hf,div_eq_mul_inv,sub_eq_add_neg]; ring

/-- Rubi's elliptic F formula over ℂ, using the principal value of the constant root.
At `a = 2, b = d = f = 1, e = i, x = 0` both cut radicands have positive real part. -/
theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads
      rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.heads .complex := by
  let R := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts])
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => sine_root_elliptic_ratio_branch_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = complexEllipticF φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ ComplexEllipticFDomain φ m := H.dom
  simp [R, rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts,
    rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm, sineRootEllipticRatioCut, sineRootEllipticArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, _, ha, _, hf, hd⟩ := hc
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
  let P := fun v => -2 * (Complex.tan (u v)) * (a*f)⁻¹ * r
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hr0 : R₀ ≠ 0 := mul_ne_zero hp (inv_ne_zero hd)
  have hlog : Complex.exp (Complex.log R₀ * 2⁻¹) = r :=
    (Complex.cpow_def_of_ne_zero hr0 _).symm
  rw [hlog] at ⊢
  have hr : r ≠ 0 := fun h => hr0 (by simpa [h] using (show r^2=R₀ from sq _).symm)
  have hAB : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := by
    filter_upwards [hF.1.1,hF.1.2,hF.2] with v ha hb hab'
    have hnz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hab'.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero ha (left_ne_zero_of_mul hnz),
      mem_slitPlane_of_sqrt_ne_zero (hb.imp_right (fun h => mul_eq_zero.2 h)) (right_ne_zero_of_mul hnz)⟩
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
  have dP : DifferentiableAt ℂ P t := ((dTan.const_mul (-2)).mul_const _).mul_const _
  have dW : HasDerivAt W (-(a*d)*(C t*f)*((B t)^2)⁻¹*R₀⁻¹) t := by
    refine ((da.fun_mul (db.fun_inv hb0)).mul_const _).congr_deriv ?_
    change (b * (C t*f) * (B t)⁻¹ + A t * (-(d*(C t*f))/(B t)^2))*R₀⁻¹ = _
    field_simp [hb0,hr0]
    dsimp only [A,B]; ring
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v)) = -4*r^2*(f^2*(a+b)*(a + -b))⁻¹ := by
    filter_upwards [cuts,hAB,hcos] with v hv hh hc
    refine ⟨hv.1,hv.2,?_⟩
    have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hh.2)
    rw [← h₁ v hk, ← h₂ v hk]
    simp only [P,Complex.tan_eq_sin_div_cos,show Complex.sin (u v) = k v from rfl,
      show Complex.cos (u v) = C v from rfl]
    field_simp [hf,ha,hk,hc,hp,hq]
    have h := Complex.sin_sq_add_cos_sq (u v)
    change k v ^ 2 + C v ^ 2 = 1 at h
    linear_combination 4 * h
  have hTan : ∀ᶠ v in 𝓝 t, Complex.tan (u v) ≠ 0 := by
    filter_upwards [hAB,hcos] with v hv hc
    rw [Complex.tan_eq_sin_div_cos]
    exact div_ne_zero (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)) hc
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_f_with_root_factors E dP
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hTan.self_of_nhds)
      (inv_ne_zero (mul_ne_zero ha hf))) hr)
    dw (mul_ne_zero (mul_ne_zero hsA (inv_ne_zero hsB)) (inv_ne_zero hr)) hw dW hconst
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hdom | exact .inl hp | exact hp | exact .inl hd | exact hd | exact .inl hq |
      exact .inl ⟨ha,hf⟩ | exact hcos |
      exact hAB.mono (fun _ hv => .inl hv.1) | exact hAB.mono (fun _ hv => .inl hv.2) |
      exact hAB.mono (fun _ hv => .inl (complex_sqrt_ne_zero hv.2)) |
      exact hAB.mono (fun _ hv => right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)) |
      exact hC.1.mono (fun v hv => .inl hv) | exact hC.2.mono (fun v hv => .inl hv) |
      exact cuts.mono (fun v hv => by change 1-w v^2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (hAB.mono fun v hv => ?_)
    · change P t * ((-(a*d)*(C t*f)*((B t)^2)⁻¹*R₀⁻¹)/(2*w t)) = (ComplexFunctions.sqrt (B t))⁻¹ * (ComplexFunctions.sqrt (A t))⁻¹
      dsimp only [P,w]
      simp only [Complex.tan_eq_sin_div_cos, show Complex.sin (u t) = k t from rfl, show Complex.cos (u t) = C t from rfl]
      field_simp [hf,ha,hr,hr0,hcos.self_of_nhds,hb0,hsA,hsB]
      rw [sq, ← show r^2 = R₀ from sq _]
      dsimp only [B,R₀]; field_simp
      rw [sq]; ring
    · dsimp only
      have hk := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv.2)
      rw [← h₁ v hk, ← h₂ v hk]
      dsimp only [P,w,r,R₀,m,A,B,k,u,C]
      simp only [mul_inv,ComplexFunctions.csc]; ring_nf

theorem rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts_holds_off_all_cuts

/-- The same integral as rule #086. Its ratio-root primitive avoids the extra cut
from the printed `sqrt(-cot²)` prefactor and works without the two ordered tests. -/
def rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm : CalculusRule :=
  { rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm with
    id := "integration.rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm"
    conditions := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.conditions
    result := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.result
    offCutComplex := rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.offCutComplex }

noncomputable def rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm.heads : List HeadSemantics :=
  rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts.heads

theorem rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm_holds_complex :
    rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm.HoldsForAllExponentsWithHeads
      rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm.heads .complex := .of_off_all_cuts (by decide) <| by
  exact rubi04_01_02_01Rule086OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormAwayFromBranchCuts_holds_off_all_cuts

end OSR.Rubi
