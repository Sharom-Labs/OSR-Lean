module

public import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRealCosecantRootLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.CosecantRootPair
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # The real cosecant logarithm away from the zero of its written numerator radical -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The radicand of the second square root in the written logarithmic prefactor. -/
def cosecantLogNumeratorRadicand : Expr :=
  .app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc
    (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))

/-- The written absolute logarithm requires this second radicand positive, not `a < 0`. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals : CalculusRule := { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs with
  id := "integration.rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:3"
  offCutReal := [cosecantLogNumeratorRadicand]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals.heads : List HeadSemantics := []

private theorem written_log_cut_leaves_point (E : HeadInterpretation ℝ) :
    let r := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      r.x r.conditions r.body r.offCutReal := by
  dsimp only
  intro env hc hN
  obtain ⟨t, ht⟩ := hN
  have K := PowerDerivativeLaws.realWithHeads E
  have hs := ht
  simp [ rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real] at hc hs
  obtain ⟨hx, hq, hf, hc, hd, ha, hb⟩ := hc
  let θ := fun v : ℝ => env "e" + env "f" * v
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hs.1.1
  obtain ⟨_, _, hp⟩ := cosecant_root_data hx hq ha hsin
  have hcos : ∃ᶠ v in 𝓝 t, Real.cos (θ v) ≠ 0 := by
    by_contra! hz
    have hθ : HasDerivAt θ (env "f") t := by
      simpa [θ] using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have e := hθ.cos.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hz)
    exact mul_ne_zero (neg_ne_zero.2 hsin.self_of_nhds) hf e
  obtain ⟨s, hcos, hN, hS, hV, hprod⟩ := (hcos.and_eventually
    ((eventually_eventually_nhds.2 ht).and (hsin.and (hs.1.2.and hp)))).exists
  have hcot : Real.cot (θ s) ≠ 0 := by rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero hcos hS
  have hpos : 0 < env "c" + env "d" * RealFunctions.csc (θ s) := by
    refine lt_of_le_of_ne hV (fun h => ?_)
    rw [← h, mul_zero] at hprod
    exact (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero ha hc)) (pow_ne_zero 2 hcot)) hprod.symm
  have hcont : ContinuousAt (fun v => env "c" + env "d" * RealFunctions.csc (θ v)) s := by
    apply ContinuousAt.const_add
    apply ContinuousAt.const_mul
    exact (by simpa [RealFunctions.csc, one_div] using (show ContinuousAt (fun v => Real.sin (θ v)) s by fun_prop).fun_inv₀ hS)
  have hsN : ∀ᶠ v in 𝓝 s, Real.sin (θ v) ≠ 0 := (show ContinuousAt (fun v => Real.sin (θ v)) s by fun_prop).eventually_ne hS
  refine ⟨s, (hN.and ((hcont.eventually (lt_mem_nhds hpos)).and hsN)).mono fun v ⟨hB, hV, hsV⟩ => ?_⟩
  refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hB, ?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.1 hz
  change DefinedWithPowers _ _ (Function.update env "x" v) cosecantLogNumeratorRadicand ∧
    0 < evalWithPowers _ _ (Function.update env "x" v) cosecantLogNumeratorRadicand
  exact ⟨by simpa [cosecantLogNumeratorRadicand, DefinedWithPowers, evalWithPowers, θ, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using hsV,
    by simpa [cosecantLogNumeratorRadicand, evalWithPowers, θ, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using hV⟩

theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals_holds_real :
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  refine ⟨written_log_cut_leaves_point E, ?_⟩
  intro env hcs t hF
  have hN := hF.mono fun _ h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
  have hF := hN.mono fun _ h => h.1
  have hVpos := hN.mono fun _ h => (h.2 cosecantLogNumeratorRadicand (by simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals])).2
  simp [CalculusRule.awayFromBranchCuts, evalWithPowers_undefinedOnBranchCutsOf, undefinedOnBranchCutsOf, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals, cosecantLogNumeratorRadicand, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs,rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,cosecantLogAbsResult,
    Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,evalArgumentsWithPowers,DefinedArgumentsWithPowers,
    K.pow_neg_one,K.pow_two,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real] at hcs hF hVpos ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hx,hq,hf,hc,hd,ha0,hb⟩ := hcs
  let θ := fun v : ℝ => e+f*v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, 0 < U v := by
    filter_upwards [hF.2.1.2,hF.2.2] with v h₁ h₂
    exact lt_of_le_of_ne h₁ (fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h₂ (by simp [U,S,θ,← h]))
  have hV : ∀ᶠ v in 𝓝 t, 0 ≤ V v := hF.1.2
  obtain ⟨hs, hk, hp⟩ := cosecant_root_data hx hq ha0 hsin
  have u0 : U t ≠ 0 := hU.self_of_nhds.ne'
  have a0 : Real.sqrt (U t) ≠ 0 := (Real.sqrt_pos_of_pos hU.self_of_nhds).ne'
  have b0 : Real.sqrt (V t) ≠ 0 := (Real.sqrt_pos_of_pos hVpos.self_of_nhds).ne'
  have K' := constant_cosecant_log_factor ha0 hb hc hf hs hk (by
    filter_upwards [hU,hV,hp] with v hU hV hp using ⟨hU,hV,hp⟩) hVpos.self_of_nhds
  have hl := ((hs.const_mul b).const_add a).div_const a
  have hLog := (Real.hasDerivAt_log (div_ne_zero u0 ha0)).comp t hl
  refine ⟨?_, ?_⟩
  · exact ⟨⟨hsin,⟨hF.2.1,hsin,hV⟩,⟨⟨hb,hf⟩,hU.mono (fun _ h => (Real.sqrt_pos_of_pos h).ne')⟩,
        hVpos.mono (fun _ h => (Real.sqrt_pos_of_pos h).ne')⟩,
      ⟨hsin,ha0⟩,hU.mono (fun _ h => h.ne'),ha0⟩
  · refine ((K'.fun_mul hLog).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · simp [S,C,θ,U,V,Real.log_abs]
    · change 0 * _ + (a*c*C t/(b*f*Real.sqrt (U t)*Real.sqrt (V t))) *
        ((U t/a)⁻¹ * (b * -(S t*C t*f) / a)) = S t * Real.sqrt (V t) * (Real.sqrt (U t))⁻¹
      have ev : Real.sqrt (V t)^2 = V t := Real.sq_sqrt hV.self_of_nhds
      have ep : U t * V t = -(a*c)*C t^2 := hp.self_of_nhds
      generalize U t = u at u0 a0 ep ⊢
      generalize V t = v at ev b0 ep
      generalize Real.sqrt u = A at a0 ⊢
      generalize Real.sqrt v = B at b0 ev ⊢
      simp only [zero_mul,zero_add]
      field_simp [ha0,hb,hf,u0,a0,b0]
      linear_combination -S t * ep - S t * u * ev

/-- Positive `a`, away from the turning point, is admitted by the written logarithm. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals_instance :
    let R := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 6 else if s = "c" then -2 else if s = "d" then 2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" v) (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have K := PowerDerivativeLaws.realWithHeads .none
  constructor
  · norm_num [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression, Toolkit.sumExpression, powerExpression, integerExpression, variableExpression,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, intValue?_two_real]
  · have h : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 6 + v)) 0 := by fun_prop
    have hs : ∀ᶠ v : ℝ in 𝓝 0, Real.sin (Real.pi / 6 + v) ∈ Set.Ioo 0 1 :=
      h.eventually (Ioo_mem_nhds (by norm_num [Real.sin_pi_div_six]) (by norm_num [Real.sin_pi_div_six]))
    filter_upwards [hs] with v ⟨hp, hlt⟩
    have hi : 1 < (Real.sin (Real.pi / 6 + v))⁻¹ := (one_lt_inv₀ hp).2 hlt
    have hu : 0 < 1 + (Real.sin (Real.pi / 6 + v))⁻¹ := by linarith
    have hv : 0 < -2 + 2 * (Real.sin (Real.pi / 6 + v))⁻¹ := by linarith
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩
    · simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
        Toolkit.productExpression, Toolkit.sumExpression, rootExpression, powerExpression, integerExpression, variableExpression,
        DefinedWithPowers, evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        intValue?_two_real, intValue?_neg_one_real, RealFunctions.csc, one_div, hp.ne', hu.le, hv.le, (Real.sqrt_pos_of_pos hu).ne']
    · simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbsOnWrittenRadicals, cosecantLogNumeratorRadicand, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, RealFunctions.csc, one_div, hp.ne', hv]

end OSR.Rubi
