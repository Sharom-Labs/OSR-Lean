module

public import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsConjugateCosecantEllipticE
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ConjugateCosecantElliptic
import OSR.Toolkit.Elliptic

@[expose] public section
noncomputable section

/-! # The written real elliptic E primitive of the conjugate cosecant pair -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- Only the conjugate balance, the written scale, and the exact nonempty radical chart. -/
def rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals : CalculusRule := { rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm with
  id := "integration.rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:19"
  offCutReal := [conjugateCosecantFirstRadicand, conjugateCosecantSecondRadicand]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

def rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals.heads : List HeadSemantics := [ellipticE]

private theorem written_radical_chart (E : HeadInterpretation ℝ) {env : String → ℝ}
    (hcd : env "c" ^ 2 = env "d" ^ 2) (hf : env "f" ≠ 0)
    (hq : 0 < env "d" * (env "b" * env "c" + env "a" * env "d")) :
    ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (undefinedOnBranchCutsOf rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals.body rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hn := (mul_ne_zero_iff.1 hq.ne').2
  obtain ⟨t, ht⟩ := conjugate_cosecant_chart_near_extremum (e := env "e") hcd hf hq
  refine ⟨t, ht.mono fun v ⟨hs,hv,hx,hy,hu⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_,?_⟩⟩
  · simpa [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      conjugateCscV, conjugateCscU, hs, hv, hu.le] using And.intro hu.le (Or.inl hv : conjugateCscV (env "c") (env "d") (env "e") (env "f") v ≠ 0 ∨ _ )
  · intro z hz
    simp only [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simpa [conjugateCosecantFirstRadicand, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hs,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real,
        conjugateCscV, conjugateCscX] using And.intro (Or.inl hv : conjugateCscV _ _ _ _ v ≠ 0 ∨ _) hx
    · simp [conjugateCosecantSecondRadicand, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hs, hn,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_neg_one_real]
      exact ⟨Or.inl hv, by
        simpa only [conjugateCscY,conjugateCscV,conjugateCscU,mul_inv,mul_comm ((env "b"*env "c"+env "a"*env "d")⁻¹)] using hy⟩

/-- On the written real chart the radical prefactor is locally constant. -/
theorem rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals_holds_real : rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨?_,?_⟩⟩
  · intro env hc _
    have K := PowerDerivativeLaws.realWithHeads E
    simp [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, intValue?_two_real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc
    exact written_radical_chart E (by linarith [hc.1]) hc.2.1 hc.2.2
  · intro env hcs t hF
    have K := PowerDerivativeLaws.realWithHeads E
    have H := EllipticEHeadHasItsMeaning.real hE
    have hval : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ,m] = realEllipticE φ m := H.val
    have hdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ,m] ↔ RealEllipticEDomain φ m := H.dom
    have h := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hF := h.mono fun _ hv => hv.1
    have hX := h.mono fun _ hv => (hv.2 conjugateCosecantFirstRadicand (by simp [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals])).2
    have hY := h.mono fun _ hv => (hv.2 conjugateCosecantSecondRadicand (by simp [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals])).2
    simp [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals,rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm, conjugateCosecantFirstRadicand,conjugateCosecantSecondRadicand,
      CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one,
      hval,hdom, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      intValue?_two_real,intValue?_neg_one_real] at hcs hF hX hY ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨hcd,hf,hq⟩ := hcs
    have hd := (mul_ne_zero_iff.1 hq.ne').1
    have hn := (mul_ne_zero_iff.1 hq.ne').2
    have hv : ∀ᶠ v in 𝓝 t, conjugateCscV c d e f v ≠ 0 := hF.2.2.mono fun _ hv =>
      K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
    have hcd' : c^2 = d^2 := by linarith
    have hY' : ∀ᶠ v in 𝓝 t, 0 < conjugateCscY a b c d e f v := by
      simpa only [conjugateCscY,conjugateCscU,conjugateCscV,mul_inv,mul_comm ((b*c+a*d)⁻¹)] using hY
    obtain ⟨hDom,hD⟩ := hasDerivAt_conjugate_cosecant_elliptic hcd' hf hq (hF.1.1.and (hv.and (hX.and hY')))
    simp only [conjugateCscArc,conjugateCscV,conjugateCscParameter,sub_eq_add_neg,conjugateCscU] at hDom
    refine ⟨?_,?_⟩
    · repeat' apply And.intro
      all_goals first | exact hF.1.1 | exact hDom.mono (fun _ h => h.1) | exact hDom.mono (fun _ h => h.2.1) |
        exact hDom.mono (fun _ h => h.2.2.1) | exact hDom.mono (fun _ h => h.2.2.2.le) |
        exact hX.mono (fun _ h => h.le) | exact hY.mono (fun _ h => h.le) | exact .inl hn |
        exact hv.mono (fun _ h => .inl h) | exact hv.mono (fun _ h => .inl ⟨hn,h⟩) |
        exact hY.mono (fun _ h => .inl ⟨⟨hd,hf⟩,Real.sqrt_ne_zero'.2 h⟩)
    · refine hD.congr_of_eventuallyEq (.of_forall fun v => ?_)
      simp [conjugateCscU,conjugateCscV,conjugateCscX,conjugateCscY,conjugateCscArc,conjugateCscParameter,sub_eq_add_neg,mul_inv,mul_comm ((b*c+a*d)⁻¹)]

/-- The chart exists even when both sign and discriminant tests of the older real variant fail. -/
theorem rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals_instance :
    let R := rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then -1 else
      if s = "c" ∨ s = "d" then -4 else if s = "f" then 1 else 0
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
        (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have K := PowerDerivativeLaws.realWithHeads .none
  constructor
  · norm_num [rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormOnWrittenRadicals, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, K.pow_two, intValue?_two_real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · apply written_radical_chart
    all_goals norm_num

end OSR.Rubi
