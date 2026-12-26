module

public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules019To046
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.HalfAngles
import OSR.Toolkit.ThreeHalfPower

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private theorem hasDerivAt_elliptic_e_with_root_factors (E : HeadInterpretation ℂ)
    {P w W : ℂ → ℂ} {m C W' t : ℂ} (hP : DifferentiableAt ℂ P t) (hP0 : P t ≠ 0)
    (hw : DifferentiableAt ℂ w t) (hw0 : w t ≠ 0)
    (hW : ∀ v, w v ^ 2 = W v) (hW' : HasDerivAt W W' t)
    (h : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m * W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m * W v)) = C) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticEDomain (ComplexFunctions.arcsin (w v)) m) ∧
      HasDerivAt (fun v => P v * (ComplexFunctions.sqrt (1 - W v) * ComplexFunctions.sqrt (1 - m * W v)) *
        complexEllipticE (ComplexFunctions.arcsin (w v)) m) (P t * (W' / (2 * w t)) * (1 - m * W t)) t := by
  have rs₁ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.1⟩, Complex.slitPlane_ne_zero hv.1⟩)
  have rs₂ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - m * w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.2.1⟩, Complex.slitPlane_ne_zero hv.2.1⟩)
  obtain ⟨_, hD, hd⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticE_of_arcsin rs₁ rs₂ hw.hasDerivAt
  have d₁ := complex_sqrt_differentiable (u := fun v => 1 - W v) h.self_of_nhds.1
    (hW'.differentiableAt.const_sub 1)
  have d₂ := complex_sqrt_differentiable (u := fun v => 1 - m * W v) h.self_of_nhds.2.1
    ((hW'.differentiableAt.const_mul m).const_sub 1)
  have r₁ := complex_sqrt_ne_zero h.self_of_nhds.1
  have r₂ := complex_sqrt_ne_zero h.self_of_nhds.2.1
  refine ⟨hD, (hasDerivAt_mul_of_sq_eventually_const (hP.fun_mul (d₁.fun_mul d₂))
    (h.mono fun v hv => by simpa [mul_pow, ComplexFunctions.sqrt] using hv.2.2)
    (mul_ne_zero hP0 (mul_ne_zero r₁ r₂)) hd).congr_deriv ?_⟩
  have he : 2 * w t * deriv w t = W' := by
    have hdW := (hw.hasDerivAt.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (hW v).symm)
    simpa using hdW.unique hW'
  change P t * (ComplexFunctions.sqrt (1 - W t) * ComplexFunctions.sqrt (1 - m * W t)) *
    ((ComplexFunctions.sqrt (1 - m * w t ^ 2)) * ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * deriv w t)) = _
  rw [hW, ← he]
  rw [← show ComplexFunctions.sqrt (1 - m * W t) ^ 2 = 1 - m * W t by simp [ComplexFunctions.sqrt]]
  field_simp [r₁]
  simp [ComplexFunctions.sqrt]

def weightedCosecantEllipticArgument : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def weightedCosecantEllipticRatioCut (positive : Bool) : Expr :=
  let k := Expr.app1 .csc weightedCosecantEllipticArgument
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let n := Expr.app2 .sub (.app2 .mul b c) (.app2 .mul a d)
  let q := Expr.app2 .add c (.app2 .mul d k)
  if positive then .app2 .div (.app2 .mul n (.app2 .sub (.int 1) k)) (.app2 .mul (.app2 .add a b) q)
  else .app2 .div (.app2 .mul (.app1 .neg n) (.app2 .add (.int 1) k)) (.app2 .mul (.app2 .sub a b) q)

/-- Principal square root of the nonzero constant ratio, defined even on the negative real axis. -/
def weightedCosecantEllipticRatioRoot : Expr := .app1 .exp (.app2 .mul
  (.app1 .ln (.app2 .mul (.app2 .add (.var "c") (.var "d")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))))
  (.pow (.int 2) (.int (-1))))

/-- The printed elliptic E primitive, off the pullbacks of its two varying square-root cuts. -/
def rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule046FourTrigPowersClosedForm with
    id := "integration.rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "A")) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) weightedCosecantEllipticRatioRoot) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul weightedCosecantEllipticRatioRoot (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .add (.var "c") (.var "d"))) (.int (-1))))])))
    offCutComplex := [weightedCosecantEllipticRatioCut true, weightedCosecantEllipticRatioCut false] }

noncomputable def rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi04_05_02_02Rule046FourTrigPowersClosedForm.heads

private theorem weighted_cosecant_elliptic_ratio_branch_cuts_thin (E : HeadInterpretation ℂ) :
    let R := rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" R.conditions R.body R.offCutComplex := by
  dsimp only
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF B hB => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts, rubi04_05_02_02Rule046FourTrigPowersClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    K.pow_two, K.pow_neg_one, intValue?_two_complex, intValue?_neg_one_complex] at hc hF
  generalize ha : env "a" = a, hb : env "b" = b, hc' : env "c" = c, hd : env "d" = d, he : env "e" = e,
    hf : env "f" = f at *
  obtain ⟨hn, hab, hcd, _, f0, _, _, _, _, _, _⟩ := hc
  have hp : a + b ≠ 0 := fun h => hab (by linear_combination (a-b)*h)
  have hm : a + -b ≠ 0 := fun h => hab (by linear_combination (a+b)*h)
  have hs := hF.1
  have hq : ∀ᶠ v in 𝓝 t, c+d*ComplexFunctions.csc (e+f*v) ≠ 0 := hF.2.1.2.2.mono fun v hv =>
    K.ne_zero _ _ (hv.resolve_left fun ⟨j,h,_⟩ => three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h))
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
  simp only [rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · refine ⟨(hq.and hs).mono fun v ⟨hv,hsv⟩ => ?_, (h₁.const_mul (mul_ne_zero hn (inv_ne_zero hp))).congr fun v => ?_⟩
    · simp [weightedCosecantEllipticRatioCut, weightedCosecantEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hsv,hp]
    · simp [weightedCosecantEllipticRatioCut, weightedCosecantEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv]; ring
  · refine ⟨(hq.and hs).mono fun v ⟨hv,hsv⟩ => ?_, (h₂.const_mul (neg_ne_zero.2 (mul_ne_zero hn (inv_ne_zero hm)))).congr fun v => ?_⟩
    · simp [weightedCosecantEllipticRatioCut, weightedCosecantEllipticArgument, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha,hb,hc',hd,he,hf,hv,hsv,hm,sub_eq_add_neg]
    · simp [weightedCosecantEllipticRatioCut, weightedCosecantEllipticArgument, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ha,hb,hc',hd,he,hf,div_eq_mul_inv,mul_inv,sub_eq_add_neg]; ring

/-- Rubi's printed elliptic E formula over ℂ. At `a = 3, A = B = b = d = f = 1,`
`c = 2, e = π/6, x = 0`, the two cut radicands are `1/16` and `3/8`. -/
theorem rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts_holds_complex :
    rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts.heads .complex := by
  let R := rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative
    (r := R) rfl rfl (by simp [R, rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts])
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_cosecant_elliptic_ratio_branch_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have he : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ ComplexEllipticEDomain φ m := H.dom
  simp [R, rubi04_05_02_02Rule046FourTrigPowersClosedFormAwayFromBranchCuts,
    rubi04_05_02_02Rule046FourTrigPowersClosedForm, weightedCosecantEllipticRatioCut, weightedCosecantEllipticArgument, weightedCosecantEllipticRatioRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    he, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue?_two_complex, intValue?_neg_one_complex, div_eq_mul_inv, mul_inv, sub_eq_add_neg] at hc hF hC ⊢
  generalize env "A" = X, env "B" = Y, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hn, hab, hcd, hABeq, hf, hA0, _, _, _, _, _⟩ := hc
  subst Y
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
  have hB : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (B v) (3 * 2⁻¹) :=
    hF.2.1.2.2.mono fun _ hv => hv.resolve_left fun ⟨j,h,_⟩ => three_half_ne_int j ((intValue?_eq_some_iff _ _).mp h)
  have hAB : ∀ᶠ v in 𝓝 t, A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.1.2,hB,hF.2.2] with v ha hb hab'
    have hb' := (pow_three_halves_eq_mul_root_of_powDefined L hb).1
    have hb0 := K.ne_zero _ _ hb
    have hnz := K.ne_zero_of_ne_zero_or_powDefined_neg_one (hab'.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨mem_slitPlane_of_sqrt_ne_zero ha (left_ne_zero_of_mul hnz), mem_slitPlane_of_rootDefined hb' hb0⟩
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
  obtain ⟨hdom,hder⟩ := hasDerivAt_elliptic_e_with_root_factors E dP
    (mul_ne_zero (mul_ne_zero (by norm_num) hb0)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn) hr) hcos.self_of_nhds)))
    dw (mul_ne_zero (mul_ne_zero hr hsA) (inv_ne_zero hsB)) hw dW hconst
  let S := -X * (a + -b) * n⁻¹
  have hmain := hder.const_mul S
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hdom | exact hp | exact hv | exact hsin | exact .inl hp | exact .inl ⟨hq,hv⟩ |
      exact hAB.mono (fun _ hh => .inl ⟨hp,Complex.slitPlane_ne_zero hh.2⟩) |
      exact hAB.mono (fun _ hh => .inl ⟨hq,Complex.slitPlane_ne_zero hh.2⟩) | exact hAB.mono (fun v hv => .inl hv.1) |
      exact hAB.mono (fun v hv => .inl hv.2) | exact hAB.mono (fun v hv => .inl (complex_sqrt_ne_zero hv.2)) |
      exact hC.1.mono (fun v hv => .inl hv) | exact hC.2.mono (fun v hv => .inl hv) |
      exact (hAB.and (cuts.and hcos)).mono (fun v ⟨hv,hc,hnz⟩ => by rw [← h₂ v (Complex.slitPlane_ne_zero hv.2)] at hc; exact .inl ⟨⟨⟨hf,hn⟩,hnz⟩, by simpa [n, neg_add] using complex_sqrt_ne_zero hc.2⟩) |
      exact cuts.mono (fun v hv => by change 1-w v^2 ∈ Complex.slitPlane; rw [hw]; exact hv.1)
  · refine (hmain.congr_deriv ?_).congr_of_eventuallyEq ((hAB.and (cuts.and hcos)).mono fun v ⟨hv,hcut,hc⟩ => ?_)
    · have hb := (pow_three_halves_eq_mul_root_of_powDefined L hB.self_of_nhds).2.2.2
      change (B t) ^ (3 * 2⁻¹ : ℂ) = B t * ComplexFunctions.sqrt (B t) at hb
      change S*(P t * ((R₀*n*(-(C t*f*k t))*((B t)^2)⁻¹)/(2*w t))*(1-m*W t)) =
        k t*(X+X*k t)*(((B t) ^ (3 * 2⁻¹ : ℂ))⁻¹*(ComplexFunctions.sqrt (A t))⁻¹)
      rw [hb, ← h₂ t hb0]
      dsimp only [S,P,w]
      field_simp [hf,hn,hr,hcos.self_of_nhds,hb0,hsA,hsB,hq]
      rw [sq, ← show r^2 = R₀ from sq _]
      field_simp [show n ≠ 0 from hn]
    · dsimp only
      have hb := Complex.slitPlane_ne_zero hv.2
      rw [← h₁ v hb, ← h₂ v hb]
      have rq := sq (1 - m * W v)
      have hz := complex_sqrt_ne_zero hcut.2
      rw [← h₂ v hb] at rq hz
      dsimp only [S,P,w,r,R₀,n,m,A,B,k,u,C] at hz rq ⊢
      rw [Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      rw [show a*d + -(b*c) = -(b*c + -(a*d)) by ring]
      generalize ComplexFunctions.sqrt (-(b*c + -(a*d)) * (1 + ComplexFunctions.csc (e+f*v)) *
        ((c+d*ComplexFunctions.csc (e+f*v))⁻¹*(a + -b)⁻¹)) = z at hz rq ⊢
      have hscalar : (1+k v)*z⁻¹ = -(a + -b)*n⁻¹*B v*z := by
        have hn' : n ≠ 0 := hn
        change z^2 = -n*(1+k v)*((B v)⁻¹*(a + -b)⁻¹) at rq
        rw [← div_eq_mul_inv, eq_comm, eq_div_iff hz]
        calc
          _ = (-(a + -b)*n⁻¹*B v)*z^2 := by ring
          _ = _ := by rw [rq]; field_simp [hn', hb, hq]
      generalize ComplexFunctions.sqrt ((b*c + -(a*d)) * (1 + -ComplexFunctions.csc (e+f*v)) *
        ((c+d*ComplexFunctions.csc (e+f*v))⁻¹*(a + b)⁻¹)) = l
      generalize complexEllipticE _ _ = F
      change (1+ComplexFunctions.csc (e+f*v))*z⁻¹ =
        -(a + -b)*(b*c + -(a*d))⁻¹*(c+d*ComplexFunctions.csc (e+f*v))*z at hscalar
      linear_combination (-2*X*l*(Complex.sin (e+f*v))*(Complex.cos (e+f*v))⁻¹ *
        (ComplexFunctions.sqrt ((c+d)*(a+b)⁻¹))⁻¹*(b*c + -(a*d))⁻¹*f⁻¹*F)*hscalar

end OSR.Rubi
