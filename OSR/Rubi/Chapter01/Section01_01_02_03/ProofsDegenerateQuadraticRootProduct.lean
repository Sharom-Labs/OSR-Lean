module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules046To052
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SquareRootCalc

@[expose] public noncomputable section

/-! # Elementary primitive when a quadratic radicand is homogeneous -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The constant root is written using a constant logarithm, so it may lie on the cut. -/
def quadraticRootProductConstantRoot : Expr := .app1 .exp (.app2 .div (.app1 .ln (.var "c")) (.int 2))

def quadraticRootProductLogArg : Expr :=
  let r := Expr.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)
  let h := quadraticRootProductConstantRoot
  .app2 .div (.var "x") (.app2 .add r h)

def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm : CalculusRule :=
  let s := Expr.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2)
  let h := quadraticRootProductConstantRoot
  { rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate with
    id := "integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm"
    x := "x"
    conditions := [.eq (.var "a") (.int 0), .ne (.var "c") (.int 0)]
    result := .app2 .mul (.app2 .div (.var "x") (.app2 .mul s h)) (.app1 .ln quadraticRootProductLogArg)
    offCutComplex := [quadraticRootProductLogArg]
    description := "Integrate the degenerate quadratic root product by a logarithm" }

def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm.heads : List HeadSemantics := []

private theorem quadratic_root_derivative (E : HeadInterpretation ℂ) (c d t : ℂ)
    (h : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (c + d * t ^ 2) 2)
    (hn : (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t ^ 2) 2 ≠ 0) :
    let R := fun v : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2
    HasDerivAt R (d * t / R t) t := by
  dsimp only
  have S := SquareRootLaws.complex E
  have hs := S.sq _ h
  have hz : c + d * t ^ 2 ≠ 0 := hs ▸ pow_ne_zero _ hn
  have hQ : HasDerivAt (fun v : ℂ => c + d * v ^ 2) (d * (2 * t ^ (2 - 1))) t := ((hasDerivAt_pow 2 t).const_mul d).const_add c
  have hR := (S.deriv _ h hz).comp t hQ
  refine hR.congr_deriv ?_
  ring

private theorem quadratic_root_log_argument (E : HeadInterpretation ℂ) (c d t : ℂ)
    (hc : c ≠ 0) (ht : t ≠ 0)
    (h : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (c + d * t ^ 2) 2)
    (hn : (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * t ^ 2) 2 ≠ 0) :
    let R := fun v : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).root (c + d * v ^ 2) 2
    let H := (FieldInterpretation.complex.withHeadInterpretation E).root c 2
    H ≠ 0 ∧ R t + H ≠ 0 ∧ HasDerivAt (fun v => v * (R v + H)⁻¹) (H / (R t * (R t + H))) t := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let R := fun v : ℂ => I.root (c + d * v ^ 2) 2
  let H := I.root c 2
  have S := SquareRootLaws.complex E
  have hs : (R t) ^ 2 = c + d * t ^ 2 := S.sq _ h
  have hH : H ^ 2 = c := complex_sqrt_sq c
  have hHn : H ≠ 0 := fun hz => hc (by simpa [hz] using hH.symm)
  have hD : R t + H ≠ 0 := by
    intro hz
    have he : R t = -H := eq_neg_of_add_eq_zero_left hz
    have hd : d = 0 := by
      have hh : d * t ^ 2 = 0 := by rw [he, neg_sq, hH] at hs; linear_combination -hs
      exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ ht)
    have hr : R t = H := by simp [R, H, hd]
    have hz' : (2 : ℂ) * H = 0 := by rw [hr] at hz; linear_combination hz
    exact hHn ((mul_eq_zero.mp hz').resolve_left two_ne_zero)
  refine ⟨hHn, hD, ?_⟩
  have hR : HasDerivAt R (d * t / R t) t := quadratic_root_derivative E c d t h hn
  refine ((hasDerivAt_id' t).fun_mul ((hR.add_const H).inv hD)).congr_deriv ?_
  change 1 * (R t + H)⁻¹ + t * (-(d * t / R t) / (R t + H)^2) = H / (R t * (R t + H))
  have hn' : R t ≠ 0 := hn
  field_simp [hn', hD]
  linear_combination hs - hH

private abbrev qInterp (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private abbrev qroot (E : HeadInterpretation ℂ) (c d v : ℂ) := (qInterp E).root (c + d * v ^ 2) 2
private abbrev sroot (E : HeadInterpretation ℂ) (b v : ℂ) := (qInterp E).root (b * v ^ 2) 2

private theorem quadratic_root_product_data (E : HeadInterpretation ℂ) {b v : ℂ}
    (h : (qInterp E).rootDefined (b * v ^ 2) 2) (hn : sroot E b v ≠ 0) : b ≠ 0 ∧ v ≠ 0 := by
  have hS := (SquareRootLaws.complex E).sq _ h
  have hq : b * v ^ 2 ≠ 0 := hS ▸ pow_ne_zero _ hn
  exact ⟨left_ne_zero_of_mul hq, fun hv => hq (by simp [hv])⟩

private theorem homogeneous_root_ratio_near (E : HeadInterpretation ℂ) {b t : ℂ}
    (h : ∀ᶠ v in 𝓝 t, (qInterp E).rootDefined (b * v ^ 2) 2 ∧ sroot E b v ≠ 0) :
    ∀ᶠ v in 𝓝 t, sroot E b v / v = sroot E b t / t := by
  obtain ⟨hb, ht⟩ := quadratic_root_product_data E h.self_of_nhds.1 h.self_of_nhds.2
  let S := SquareRootLaws.complex E
  have hS := (S.deriv _ h.self_of_nhds.1 (mul_ne_zero hb (pow_ne_zero _ ht))).comp t ((hasDerivAt_pow 2 t).const_mul b)
  have hs : ∀ᶠ v in 𝓝 t, (sroot E b v / v) ^ 2 = b := by
    filter_upwards [h, continuousAt_id.eventually_ne ht] with v hv hv0
    change v ≠ 0 at hv0
    rw [div_pow, S.sq _ hv.1, mul_div_cancel_right₀ _ (pow_ne_zero _ hv0)]
  exact eventually_const_of_sq (hS.continuousAt.div continuousAt_id ht) hb hs

private theorem quadratic_root_product_factor (E : HeadInterpretation ℂ) {b c t : ℂ}
    (h : ∀ᶠ v in 𝓝 t, (qInterp E).rootDefined (b * v ^ 2) 2 ∧ sroot E b v ≠ 0) :
    HasDerivAt (fun v => v / (sroot E b v * (qInterp E).root c 2)) 0 t := by
  let H := (qInterp E).root c 2
  have ht := (quadratic_root_product_data E h.self_of_nhds.1 h.self_of_nhds.2).2
  have hk := homogeneous_root_ratio_near E h
  refine (hasDerivAt_const t (((sroot E b t / t) * H)⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [hk, continuousAt_id.eventually_ne ht] with v hv hv0
  change v ≠ 0 at hv0
  change v / (sroot E b v * H) = _
  change sroot E b v / v = sroot E b t / t at hv
  rw [← hv, div_mul_eq_mul_div, inv_div]


private theorem quadratic_root_constant_eq (E : HeadInterpretation ℂ) {c : ℂ} (hc : c ≠ 0) :
    (qInterp E).exp ((qInterp E).ln c / 2) = (qInterp E).root c 2 := by
  change Complex.exp (Complex.log c / 2) = ComplexFunctions.sqrt c
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero hc, div_eq_mul_inv]

private theorem quadratic_root_constant_eq_mul (E : HeadInterpretation ℂ) {c : ℂ} (hc : c ≠ 0) :
    (qInterp E).exp ((qInterp E).ln c * 2⁻¹) = (qInterp E).root c 2 :=
  quadratic_root_constant_eq E hc

set_option maxHeartbeats 800000 in
theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm.heads rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm.heads, AllHeadsHaveMeaning], fun E _ => ⟨?_, ?_⟩⟩
  · apply branchCutsAreThin_of_hasNonzeroDerivativeNear
    intro env hc t hF e he
    obtain rfl : e = quadraticRootProductLogArg := List.mem_singleton.1 he
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, -eventually_and] at hc hF
    obtain ⟨ha, hc⟩ := hc
    simp only [ha, zero_add] at hF
    let I := qInterp E
    let R := qroot E (env "c") (env "d")
    let H := I.root (env "c") 2
    have hd : ∀ᶠ v in 𝓝 t, H ≠ 0 ∧ R v + H ≠ 0 ∧ HasDerivAt (fun w => w * (R w + H)⁻¹) (H / (R v * (R v + H))) v ∧ R v ≠ 0 := by
      filter_upwards [hF] with v hv
      obtain ⟨⟨hs, hr⟩, hn⟩ := hv
      have hp := mul_ne_zero_iff.mp (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hn.imp_left (fun q => mul_ne_zero q.1 q.2)))
      have ht := (quadratic_root_product_data E hs hp.1).2
      exact ⟨(quadratic_root_log_argument E _ _ _ hc ht hr hp.2).1,
        (quadratic_root_log_argument E _ _ _ hc ht hr hp.2).2.1,
        (quadratic_root_log_argument E _ _ _ hc ht hr hp.2).2.2, hp.2⟩
    refine ⟨?_, fun v => H / (R v * (R v + H)), ?_⟩
    · filter_upwards [hF, hd] with v hv hn
      simpa [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, quadraticRootProductLogArg, DefinedWithPowers, evalWithPowers, K.pow_two, R, H, quadraticRootProductConstantRoot, quadratic_root_constant_eq E hc, quadratic_root_constant_eq_mul E hc] using And.intro (And.intro hv.1.2 (show I.lnDefined (env "c") from hc)) hn.2.1
    · filter_upwards [nhdsWithin_le_nhds hd] with v hv
      have hfun : (fun w => evalWithPowers I (PowerExtension.complexWithHeads E) (Function.update env "x" w) quadraticRootProductLogArg) =
          fun w => w * (R w + H)⁻¹ := by
        funext w
        simp [quadraticRootProductLogArg, evalWithPowers, K.pow_two, R, H, I, qroot, div_eq_mul_inv, quadraticRootProductConstantRoot, quadratic_root_constant_eq E hc, quadratic_root_constant_eq_mul E hc]
      change HasDerivAt (fun w => evalWithPowers I (PowerExtension.complexWithHeads E) (Function.update env "x" w) quadraticRootProductLogArg) _ v ∧ _
      rw [hfun]
      exact ⟨hv.2.2.1, div_ne_zero hv.1 (mul_ne_zero hv.2.2.2 hv.2.1)⟩
  · simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
      CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm,
      rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate]
    intro env hc t ht
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    have hNear := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ [_]).1 hv
    have hF := hNear.mono fun _ h => h.1
    have hCut := hNear.mono fun _ h => (h.2 _ List.mem_cons_self).2
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_two, K.pow_neg_one, -eventually_and] at hc hF
    obtain ⟨ha, hc⟩ := hc
    let I := qInterp E
    let R := qroot E (env "c") (env "d")
    let S := sroot E (env "b")
    let H := I.root (env "c") 2
    simp only [ha, zero_add] at hF
    have hSR : ∀ᶠ v in 𝓝 t, I.rootDefined (env "b" * v ^ 2) 2 ∧ I.rootDefined (env "c" + env "d" * v ^ 2) 2 ∧ S v ≠ 0 ∧ R v ≠ 0 := by
      filter_upwards [hF] with v hv
      exact ⟨hv.1.1, hv.1.2, mul_ne_zero_iff.mp (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.2.imp_left (fun q => mul_ne_zero q.1 q.2)))⟩
    have hCut' : ∀ᶠ v in 𝓝 t, v * (R v + H)⁻¹ ∈ Complex.slitPlane := by
      filter_upwards [hCut] with v hv
      simpa [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, quadraticRootProductLogArg, evalWithPowers, K.pow_two, R, H, I, qroot,
        div_eq_mul_inv, quadraticRootProductConstantRoot, quadratic_root_constant_eq E hc, quadratic_root_constant_eq_mul E hc] using hv
    have hArg : ∀ᶠ v in 𝓝 t, H ≠ 0 ∧ R v + H ≠ 0 ∧ HasDerivAt (fun w => w * (R w + H)⁻¹) (H / (R v * (R v + H))) v := by
      filter_upwards [hSR] with v hv
      exact quadratic_root_log_argument E _ _ _ hc (quadratic_root_product_data E hv.1 hv.2.2.1).2 hv.2.1 hv.2.2.2
    have ⟨hH, hD, hW⟩ := hArg.self_of_nhds
    have ⟨hs, _, hsn, hrn⟩ := hSR.self_of_nhds
    have ht := (quadratic_root_product_data E hs hsn).2
    have hM := quadratic_root_product_factor E (c := env "c") (hSR.mono fun _ h => ⟨h.1, h.2.2.1⟩)
    have hL := (Complex.hasDerivAt_log hCut'.self_of_nhds).comp t hW
    refine ⟨?_, ?_⟩
    · filter_upwards [hSR, hArg, hCut'] with v hv ha' hL
      have hcD : I.lnDefined (env "c") := hc
      have hLD : I.lnDefined (v * (R v + H)⁻¹) := Complex.slitPlane_ne_zero hL
      simpa [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, quadraticRootProductLogArg, DefinedWithPowers, evalWithPowers, ha, K.pow_two,
        R, S, H, I, qroot, sroot, div_eq_mul_inv, quadraticRootProductConstantRoot, quadratic_root_constant_eq E hc, quadratic_root_constant_eq_mul E hc] using
          And.intro (And.intro (And.intro hv.1 hcD) (mul_ne_zero hv.2.2.1 hH))
            (And.intro (And.intro (And.intro hv.2.1 hcD) ha'.2.1) hLD)
    · simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm, rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, quadraticRootProductLogArg, evalWithPowers, K.pow_two, K.pow_neg_one,
        ha, quadraticRootProductConstantRoot, quadratic_root_constant_eq E hc, quadratic_root_constant_eq_mul E hc, div_eq_mul_inv]
      have h := hM.fun_mul hL
      change HasDerivAt (fun v => v * (H⁻¹ * (S v)⁻¹) * Complex.log (v * (R v + H)⁻¹)) ((R t)⁻¹ * (S t)⁻¹) t
      refine (h.congr_of_eventuallyEq (.of_forall fun v => by simp [div_eq_mul_inv, H, S, I, Function.comp_def])).congr_deriv ?_
      change 0 * Complex.log _ + (t / (S t * H)) * ((t * (R t + H)⁻¹)⁻¹ * (H / (R t * (R t + H)))) = (R t)⁻¹ * (S t)⁻¹
      field_simp [ht, hsn, hrn, hH, hD]
      simp

def quadraticRootProductLogSample (k : String) : ℂ :=
  if k = "a" ∨ k = "d" then 0 else 1

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm_instance :
    let r := rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex quadraticRootProductLogSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update quadraticRootProductLogSample "x" 1)
      (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  norm_num [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormLogarithm,
    rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate,
    quadraticRootProductLogSample, quadraticRootProductLogArg, quadraticRootProductConstantRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, undefinedOnBranchCutsOf,
    FieldInterpretation.complex, PowerExtension.complex, Expr.closed, ComplexFunctions.sqrt,
    Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

/-- When both radicands are homogeneous the two local root factors give a reciprocal, without a logarithm cut. -/
def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal : CalculusRule :=
  let s := Expr.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2)
  let r := Expr.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2)
  { rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate with
    id := "integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal"
    conditions := [.eq (.var "a") (.int 0), .eq (.var "c") (.int 0)]
    result := .app2 .div (.app1 .neg (.var "x")) (.app2 .mul s r)
    description := "Integrate the product of two inverse homogeneous roots by a reciprocal" }

def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal_holds_complex :
    rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal.HoldsForAllExponentsWithHeads
      rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents (qInterp E) (PowerExtension.complexWithHeads E) "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal,
    rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
    -eventually_and] at hc hF ⊢
  simp only [hc.1, hc.2, zero_add] at hF ⊢
  let S := sroot E (env "b")
  let R := sroot E (env "d")
  have hB : ∀ᶠ v in 𝓝 t, (qInterp E).rootDefined (env "b" * v ^ 2) 2 ∧ (qInterp E).rootDefined (env "d" * v ^ 2) 2 ∧ S v ≠ 0 ∧ R v ≠ 0 := by
    filter_upwards [hF] with v hv
    exact ⟨hv.1.1, hv.1.2, mul_ne_zero_iff.mp (K.ne_zero_of_ne_zero_or_powDefined_neg_one (hv.2.imp_left (fun q => mul_ne_zero q.1 q.2)))⟩
  refine ⟨hB.mono (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩), ?_⟩
  have ⟨hs, _, hsn, hrn⟩ := hB.self_of_nhds
  have ht := (quadratic_root_product_data E hs hsn).2
  let q := (S t / t) * (R t / t)
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero hsn ht) (div_ne_zero hrn ht)
  have hS := homogeneous_root_ratio_near E (hB.mono fun _ hv => ⟨hv.1, hv.2.2.1⟩)
  have hR := homogeneous_root_ratio_near E (hB.mono fun _ hv => ⟨hv.2.1, hv.2.2.2⟩)
  have h := (((hasDerivAt_id' t).inv ht).const_mul (-q⁻¹))
  change HasDerivAt (fun v => -v / (S v * R v)) ((R t)⁻¹ * (S t)⁻¹) t
  rw [← mul_inv_rev]
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hS, hR, hB, continuousAt_id.eventually_ne ht] with v hvS hvR hv hv0
    change v ≠ 0 at hv0
    have hs' : S v = (S t / t) * v := (div_eq_iff hv0).mp hvS
    have hr' : R v = (R t / t) * v := (div_eq_iff hv0).mp hvR
    change -v / (S v * R v) = -q⁻¹ * v⁻¹
    rw [hs', hr']
    dsimp [q]
    field_simp [ht, hv0, hsn, hrn]
  · change -q⁻¹ * (-(1 : ℂ) / t ^ 2) = (S t * R t)⁻¹
    dsimp [q]
    field_simp [ht, hsn, hrn]

def quadraticRootProductReciprocalSample (k : String) : ℂ := if k = "a" ∨ k = "c" then 0 else 1

theorem rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal_instance :
    let r := rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex quadraticRootProductReciprocalSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex quadraticRootProductReciprocalSample r.body := by
  norm_num [rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormReciprocal,
    rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate,
    quadraticRootProductReciprocalSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Expr.closed, ComplexFunctions.sqrt,
    Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi
