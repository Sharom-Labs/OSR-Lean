module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules019To046
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticRootFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

def cosecantEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def cosecantEllipticRatioCut (positive : Bool) : Expr :=
  let k := Expr.app1 .csc cosecantEllipticArgument
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let n := Expr.app2 .sub (.app2 .mul b c) (.app2 .mul a d)
  let q := Expr.app2 .add c (.app2 .mul d k)
  if positive then .app2 .div (.app2 .mul n (.app2 .sub (.int 1) k)) (.app2 .mul (.app2 .add a b) q)
  else .app2 .div (.app2 .mul (.app1 .neg n) (.app2 .add (.int 1) k)) (.app2 .mul (.app2 .sub a b) q)

/-- Principal square root of the nonzero constant ratio, defined even on the negative real axis. -/
def cosecantEllipticRatioRoot : Expr := .app1 .exp (.app2 .mul
  (.app1 .ln (.app2 .mul (.app2 .add (.var "c") (.var "d")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))))
  (.pow (.int 2) (.int (-1))))

/-- The printed elliptic F primitive, off the pullbacks of its two varying square-root cuts. -/
def rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) cosecantEllipticRatioRoot) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul cosecantEllipticRatioRoot (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .add (.var "c") (.var "d"))) (.int (-1))))])))
    offCutComplex := [cosecantEllipticRatioCut true, cosecantEllipticRatioCut false] }

noncomputable def rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.heads

private theorem cosecant_elliptic_ratio_branch_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts, rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    K.pow_two, intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "a" = a, hb : env "b" = b, hc' : env "c" = c, hd : env "d" = d, he : env "e" = e,
    hf : env "f" = f at *
  obtain ⟨hn, hab, hcd, f0, _, _, _, _⟩ := hc
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hq : ∀ᶠ v in 𝓝 t, c+d*ComplexFunctions.csc (e+f*v) ≠ 0 := hF.2.2.mono fun v hv hx => by
    apply K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.imp_left fun h => mul_ne_zero h.1 h.2)
    simp [hx,ComplexFunctions.sqrt]
  have hs := hF.1
  have hk := cosecant_hasNonzeroDerivativeNear (e := e) f0 hs
  have h₁ : HasNonzeroDerivativeNear t (fun v => (1 - ComplexFunctions.csc (e+f*v)) * (c+d*ComplexFunctions.csc (e+f*v))⁻¹) := by
    refine hk.ratio (α := 1) (β := -1) ?_ hq |>.congr fun v => ?_
    · intro hh
      apply hcd
      linear_combination -(c-d)*hh
    · ring
  have h₂ : HasNonzeroDerivativeNear t (fun v => (1 + ComplexFunctions.csc (e+f*v)) * (c+d*ComplexFunctions.csc (e+f*v))⁻¹) := by
    refine hk.ratio (α := 1) (β := 1) ?_ hq |>.congr fun v => ?_
    · intro hh
      apply hcd
      linear_combination (c+d)*hh
    · ring
  simp only [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨(hq.and hs).mono fun v ⟨hv,hsv⟩ => ?_, (h₁.const_mul (mul_ne_zero hn (inv_ne_zero hp))).congr fun v => ?_⟩
    · simp [cosecantEllipticRatioCut, cosecantEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hsv,hp]
    · simp [cosecantEllipticRatioCut, cosecantEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv]; ring
  · refine ⟨(hq.and hs).mono fun v ⟨hv,hsv⟩ => ?_, (h₂.const_mul (neg_ne_zero.2 (mul_ne_zero hn (inv_ne_zero hm)))).congr fun v => ?_⟩
    · simp [cosecantEllipticRatioCut, cosecantEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hsv,hm,sub_eq_add_neg]
    · simp [cosecantEllipticRatioCut, cosecantEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv,sub_eq_add_neg]; ring

/-- Rubi's printed elliptic F formula over ℂ. At `a = 3, b = d = f = 1,`
`c = 2, e = π/6, x = 0`, the two cut radicands are `1/16` and `3/8`. -/
theorem rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  let R := rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts])
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => cosecant_elliptic_ratio_branch_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = complexEllipticF φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ ComplexEllipticFDomain φ m := H.dom
  simp [R, rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormAwayFromBranchCuts,
    rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm, cosecantEllipticRatioCut, cosecantEllipticArgument, cosecantEllipticRatioRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hn, hab, hcd, hf, _, _, _, _⟩ := hc
  let n := b*c + -(a*d)
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hq : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hv : c + d ≠ 0 := fun h => hcd (by linear_combination (c-d)*h)
  have hx : c + -d ≠ 0 := fun h => hcd (by linear_combination (c+d)*h)
  let u := fun v => e+f*v
  let k := fun v => ComplexFunctions.csc (u v)
  let A := fun v => a+b*k v
  let B := fun v => c+d*k v
  let C := fun v => Complex.cot (u v)
  let R₀ := (c+d)*(a+b)⁻¹
  let r := ComplexFunctions.sqrt R₀
  let m := (a+b)*(c + -d)*((c+d)⁻¹*(a + -b)⁻¹)
  let W := fun v => R₀ * A v * (B v)⁻¹
  let w := fun v => r * ComplexFunctions.sqrt (A v) * (ComplexFunctions.sqrt (B v))⁻¹
  let P := fun v => -2 * B v * (f * n * r * C v)⁻¹
  have sq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => by simp [ComplexFunctions.sqrt]
  have hR : R₀ ≠ 0 := mul_ne_zero hv (inv_ne_zero hp)
  have hr : r ≠ 0 := fun h => hR ((sq R₀).symm.trans (by change r ^ 2 = 0; rw [h]; simp))
  have hlog : Complex.exp (Complex.log R₀ * 2⁻¹) = r := (Complex.cpow_def_of_ne_zero hR _).symm
  rw [show Complex.exp (Complex.log ((c+d)*(a+b)⁻¹) * 2⁻¹) = r from hlog]
  have hsin := hF.1
  have hAB : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.1.2,hF.2.1.2.2,hF.2.2] with v ha hb hab'
    have hnz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hab'.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero ha (left_ne_zero_of_mul hnz),
      mem_slitPlane_of_sqrt_ne_zero hb (right_ne_zero_of_mul hnz)⟩
  have ha0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.1
  have hb0 := Complex.slitPlane_ne_zero hAB.self_of_nhds.2
  have hsA := complex_sqrt_ne_zero hAB.self_of_nhds.1
  have hsB := complex_sqrt_ne_zero hAB.self_of_nhds.2
  have hw (v : ℂ) : w v ^ 2 = W v := by simp [w,W,r,mul_pow,inv_pow,sq]
  have h₁ (v : ℂ) (hb : B v ≠ 0) : n*(1 + -k v)*((B v)⁻¹*(a+b)⁻¹) = 1 - W v := by
    dsimp [n,k,W,R₀,A,B] at hb ⊢
    field_simp; ring
  have h₂ (v : ℂ) (hb : B v ≠ 0) : -n*(1 + k v)*((B v)⁻¹*(a + -b)⁻¹) = 1 - m*W v := by
    dsimp [n,k,W,m,R₀,A,B] at hb ⊢
    field_simp; ring
  have cuts : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane := by
    filter_upwards [hC.1,hC.2,hAB] with v h1 h2 h3
    exact ⟨h₁ v (Complex.slitPlane_ne_zero h3.2) ▸ h1, h₂ v (Complex.slitPlane_ne_zero h3.2) ▸ (by simpa [n,k,u,B, neg_add] using h2)⟩
  have hcos : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by
    filter_upwards [cuts,hAB,hsin] with v hv hv' hs hc
    have hcb := Complex.slitPlane_ne_zero hv'.2
    have hsq : k v ^ 2 = 1 := by
      have h := neg_cot_sq_eq_one_sub_csc_sq hs
      change -C v ^ 2 = 1-k v ^ 2 at h
      rw [hc] at h
      linear_combination h
    apply mul_ne_zero (Complex.slitPlane_ne_zero hv.1) (Complex.slitPlane_ne_zero hv.2)
    rw [← h₁ v hcb, ← h₂ v hcb]
    linear_combination n^2*((B v)⁻¹)^2*(a+b)⁻¹*(a + -b)⁻¹ * hsq
  have ht : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add e
  have hs0 := hsin.self_of_nhds
  have dk : HasDerivAt k (-(C t*f*k t)) t := by
    refine (cosecant_deriv hs0).congr_deriv ?_
    simp only [C,k,Complex.cot_eq_cos_div_sin,ComplexFunctions.csc,inv_pow,div_eq_mul_inv]
    ring
  have da := (dk.const_mul b).const_add a
  have db := (dk.const_mul d).const_add c
  have dc : DifferentiableAt ℂ C t := by
    simpa only [C,Complex.cot_eq_cos_div_sin,Function.comp_def] using
      (Complex.differentiableAt_cos.comp t ht.differentiableAt).fun_div
        (Complex.differentiableAt_sin.comp t ht.differentiableAt) hs0
  have dw : DifferentiableAt ℂ w t :=
    ((complex_sqrt_differentiable hAB.self_of_nhds.1 da.differentiableAt).const_mul r).fun_mul
      ((complex_sqrt_differentiable hAB.self_of_nhds.2 db.differentiableAt).inv hsB)
  have dP : DifferentiableAt ℂ P t := (db.differentiableAt.const_mul (-2)).fun_mul
    ((dc.const_mul (f*n*r)).inv (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn) hr) hcos.self_of_nhds))
  have dW : HasDerivAt W (R₀*n*(-(C t*f*k t))*((B t)^2)⁻¹) t := by
    refine ((da.const_mul R₀).fun_mul (db.fun_inv hb0)).congr_deriv ?_
    change R₀ * (b * (-(C t*f*k t))) * (B t)⁻¹ + R₀ * A t * (-(d*(-(C t*f*k t)))/(B t)^2) = _
    field_simp [hb0]
    dsimp [n,A,B]
    ring
  have hconst : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m*W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m*W v))  = 4*(f^2*r^2*(a+b)*(a + -b))⁻¹ := by
    filter_upwards [cuts,hAB,hcos,hsin] with v h1 hv hc hs
    refine ⟨h1.1,h1.2,?_⟩
    have hb := Complex.slitPlane_ne_zero hv.2
    rw [← h₁ v hb, ← h₂ v hb]
    simp only [P,mul_pow,inv_pow]
    field_simp [hf,hn,hr,hc,hb,hp,hq]
    have h := neg_cot_sq_eq_one_sub_csc_sq hs
    change -C v ^ 2 = 1-k v ^ 2 at h
    have hn' : b*c-a*d ≠ 0 := by simpa only [sub_eq_add_neg] using hn
    have hN := mul_inv_cancel₀ hn'
    linear_combination (4*k v^2-4)*hN + 4*h
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_f_with_root_factors E dP
    (mul_ne_zero (mul_ne_zero (by norm_num) hb0)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn) hr) hcos.self_of_nhds)))
    dw (mul_ne_zero (mul_ne_zero hr hsA) (inv_ne_zero hsB)) hw dW hconst
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hdom | exact hp | exact hv | exact hsin | exact .inl hp | exact .inl ⟨hq,hv⟩ |
      exact (hAB.and hcos).mono (fun _ hh => .inl ⟨⟨hf,hn⟩,hh.2⟩) |
      exact hAB.mono (fun _ hh => .inl ⟨hp,Complex.slitPlane_ne_zero hh.2⟩) |
      exact hAB.mono (fun _ hh => .inl ⟨hq,Complex.slitPlane_ne_zero hh.2⟩) | exact hAB.mono (fun v hv => .inl hv.1) |
      exact hAB.mono (fun v hv => .inl hv.2) | exact hAB.mono (fun v hv => .inl (complex_sqrt_ne_zero hv.2)) |
      exact hC.1.mono (fun v hv => .inl hv) | exact hC.2.mono (fun v hv => .inl hv) |
      exact cuts.mono (fun v hv => by change 1-w v^2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (hAB.mono fun v hv => ?_)
    · change P t * ((R₀*n*(-(C t*f*k t))*((B t)^2)⁻¹)/(2*w t)) = k t * ((ComplexFunctions.sqrt (B t))⁻¹ * (ComplexFunctions.sqrt (A t))⁻¹)
      dsimp only [P,w]
      field_simp [hf,hn,hr,hcos.self_of_nhds,hb0,hsA,hsB]
      rw [sq, ← show r^2 = R₀ from sq _]
      field_simp [show n ≠ 0 from hn]
    · dsimp only
      have hb := Complex.slitPlane_ne_zero hv.2
      rw [← h₁ v hb, ← h₂ v hb]
      dsimp only [P,w,r,R₀,n,m,A,B,k,u,C]
      rw [Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin]

      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring_nf

end OSR.Rubi
