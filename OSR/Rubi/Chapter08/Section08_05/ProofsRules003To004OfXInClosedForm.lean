module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_05.StatedRules003To004
public import OSR.Toolkit.HypergeometricIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`),
`HypergeometricPFQ` (`PFQCalc`) and the integral function (`IsHypergeometricSinhIntegral`, `IsHypergeometricCoshIntegral`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {S : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

theorem rubi08_05Rule003SinhIntegralOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (oc : IsHypergeometricSinhIntegral I F ⟨"rubi1", "SinhIntegral"⟩ S 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_05Rule003SinhIntegralOverXClosedForm.conditions rubi08_05Rule003SinhIntegralOverXClosedForm.body rubi08_05Rule003SinhIntegralOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_05Rule003SinhIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, oc.head, oc.dom, hc.head3, hc.dom3,
    K.pow_neg_one, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_sinhIntegral_div 1 (env "b") ht
  rw [← oc.eq] at h
  simpa using h

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_05Rule004CoshIntegralOverXClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (ec : IsHypergeometricCoshIntegral I F ⟨"rubi1", "CoshIntegral"⟩ S 1 γ D)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi08_05Rule004CoshIntegralOverXClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_05Rule004CoshIntegralOverXClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_05Rule004CoshIntegralOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_05Rule004CoshIntegralOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_05Rule004CoshIntegralOverXClosedForm.body) t := by
  simp [rubi08_05Rule004CoshIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom_iff, ec.gamma, ec.gamma_dom, hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨⟨hD.mono ec.dom, hF.1.mono fun v hv => ec.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_coshIntegral_div 1 b γ (ec.ne_zero _ hD.self_of_nhds) hcs
    (ec.ln _ hD.self_of_nhds) (ec.ln _ hbt)
  rw [← ec.eq _ hbt] at h
  simpa using h

theorem rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (ec : IsHypergeometricCoshIntegral I F ⟨"rubi1", "CoshIntegral"⟩ S 1 γ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.conditions rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.body
      rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate])
  refine rubi08_05Rule004CoshIntegralOverXClosedForm_result_hasDerivAt_integrand K hc ec env t
    (fun c hc => hcs c (by
      simp only [rubi08_05Rule004CoshIntegralOverXClosedForm, rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.dom_iff] at hcs hF
  generalize env "b" = b at *
  exact hF.1.mono fun v hv => (ec.pos _ v hpos hv).2

theorem Section08_05.allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi08_05Rule003SinhIntegralOverXClosedForm.heads ∧ AllHeadsHaveMeaning HeadSemantics.real rubi08_05Rule004CoshIntegralOverXClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_05Rule003SinhIntegralOverXClosedForm.heads, rubi08_05Rule004CoshIntegralOverXClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem Section08_05.allHeadsHaveMeaning_complex :
    AllHeadsHaveMeaning HeadSemantics.complex rubi08_05Rule003SinhIntegralOverXClosedForm.heads ∧ AllHeadsHaveMeaning HeadSemantics.complex rubi08_05Rule004CoshIntegralOverXClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_05Rule003SinhIntegralOverXClosedForm.heads, rubi08_05Rule004CoshIntegralOverXClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem Section08_05.isHypergeometricSinhIntegral_sinhIntegral_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi08_05Rule003SinhIntegralOverXClosedForm.heads) :
    IsHypergeometricSinhIntegral (FieldInterpretation.real.withHeadInterpretation E) realHypergeometricPFQ ⟨"rubi1", "SinhIntegral"⟩
      Heads.realSinhIntegral 1 := by
  have h := hE Heads.sinhIntegral (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    realHypergeometricPFQ_interpretationLaws.sinhIntegral_eq_hypergeometric Real.hasDerivAt_exp Real.exp_zero one_ne_zero
      (fun u => by rw [Real.sinh_eq]; simp) (by simp [Heads.realSinhIntegral, realSlopeIntegral])
      Heads.hasDerivAt_realSinhIntegral⟩

theorem Section08_05.isHypergeometricSinhIntegral_sinhIntegral_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi08_05Rule003SinhIntegralOverXClosedForm.heads) :
    IsHypergeometricSinhIntegral (FieldInterpretation.complex.withHeadInterpretation E) hypergeometricPFQ ⟨"rubi1", "SinhIntegral"⟩
      Heads.complexSinhIntegral 1 := by
  have h := hE Heads.sinhIntegral (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    pfqLaws_hypergeometricPFQ.sinhIntegral_eq_hypergeometric Complex.hasDerivAt_exp Complex.exp_zero one_ne_zero
      (fun u => by rw [Complex.sinh]; simp)
      (by simp [Heads.complexSinhIntegral, complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
      Heads.hasDerivAt_complexSinhIntegral⟩

theorem Section08_05.isHypergeometricCoshIntegral_coshIntegral_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi08_05Rule004CoshIntegralOverXClosedForm.heads) :
    IsHypergeometricCoshIntegral (FieldInterpretation.real.withHeadInterpretation E) realHypergeometricPFQ ⟨"rubi1", "CoshIntegral"⟩
      Heads.realCoshIntegral 1 Real.eulerMascheroniConstant (Set.Ioi 0) := by
  have h := hE Heads.coshIntegral (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral, Heads.eulerGamma] at h hg
  refine ⟨.real E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl, fun u _ => ?_⟩
  rw [Heads.realCoshIntegral, realHypergeometricPFQ_interpretationLaws.coshIntegral_sub_log_eq_hypergeometric (c := 1) Real.hasDerivAt_exp
    Real.exp_zero (fun u => by rw [Real.cosh_eq]; simp) (by simp [realSlopeIntegral])
    (hasDerivAt_realSlopeIntegral Real.differentiable_cosh)]
  rfl

theorem Section08_05.isHypergeometricCoshIntegral_coshIntegral_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi08_05Rule004CoshIntegralOverXClosedForm.heads) :
    IsHypergeometricCoshIntegral (FieldInterpretation.complex.withHeadInterpretation E) hypergeometricPFQ ⟨"rubi1", "CoshIntegral"⟩
      Heads.complexCoshIntegral 1 Real.eulerMascheroniConstant Complex.slitPlane := by
  have h := hE Heads.coshIntegral (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral, Heads.eulerGamma] at h hg
  refine ⟨.complex E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl,
    fun u _ => ?_⟩
  rw [Heads.complexCoshIntegral, pfqLaws_hypergeometricPFQ.coshIntegral_sub_log_eq_hypergeometric (c := 1) Complex.hasDerivAt_exp
    Complex.exp_zero (fun u => by rw [Complex.cosh]; simp)
    (by simp [complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cosh)]
  rfl

theorem rubi08_05Rule003SinhIntegralOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule003SinhIntegralOverXClosedForm.heads rubi08_05Rule003SinhIntegralOverXClosedForm .real :=
  ⟨Section08_05.allHeadsHaveMeaning_real.1, fun E hE => rubi08_05Rule003SinhIntegralOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (.tail _ (.head _)) hE)
    (Section08_05.isHypergeometricSinhIntegral_sinhIntegral_real hE)⟩

theorem rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.heads rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate .real :=
  ⟨Section08_05.allHeadsHaveMeaning_real.2, fun E hE => rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (.real (.tail _ (.head _)) hE) (Section08_05.isHypergeometricCoshIntegral_coshIntegral_real hE)⟩

theorem rubi08_05Rule003SinhIntegralOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule003SinhIntegralOverXClosedForm.heads rubi08_05Rule003SinhIntegralOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.allHeadsHaveMeaning_complex.1, fun E hE => rubi08_05Rule003SinhIntegralOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (.tail _ (.head _)) hE)
    (Section08_05.isHypergeometricSinhIntegral_sinhIntegral_complex hE)⟩

theorem rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate.heads rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_05.allHeadsHaveMeaning_complex.2, fun E hE => rubi08_05Rule004CoshIntegralOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.head _)) hE) (Section08_05.isHypergeometricCoshIntegral_coshIntegral_complex hE)⟩

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_05Rule004CoshIntegralOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_05Rule004CoshIntegralOverXClosedForm.heads rubi08_05Rule004CoshIntegralOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_05Rule004CoshIntegralOverXClosedForm]) Section08_05.allHeadsHaveMeaning_complex.2
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  refine rubi08_05Rule004CoshIntegralOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.head _)) hE) (Section08_05.isHypergeometricCoshIntegral_coshIntegral_complex hE) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_05Rule004CoshIntegralOverXClosedForm] using hv (.var "x") (by simp [rubi08_05Rule004CoshIntegralOverXClosedForm])

end

end OSR.Rubi
