module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter08.Section08_04.StatedRules003To004
public import OSR.Toolkit.HypergeometricIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

/-! # Rubi section 8.4: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation over ℂ with the power laws (`PowerDerivativeLaws`),
`HypergeometricPFQ` (`PFQCalc`) and the integral function (`IsHypergeometricSinhIntegral`, `IsHypergeometricCoshIntegral`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {I : FieldInterpretation ℂ} {P : PowerExtension I}
  {F : Multiset ℂ → Multiset ℂ → ℂ → ℂ} {S : ℂ → ℂ} {γ : ℂ} {D : Set ℂ}

theorem rubi08_04Rule003SinIntegralOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (oc : IsHypergeometricSinhIntegral I F ⟨"rubi1", "SinIntegral"⟩ S Complex.I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_04Rule003SinIntegralOverXClosedForm.conditions rubi08_04Rule003SinIntegralOverXClosedForm.body rubi08_04Rule003SinIntegralOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_04Rule003SinIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, oc.head, oc.dom, hc.head3, hc.dom3, hi, hi',
    K.pow_neg_one, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hF.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_sinhIntegral_div Complex.I (env "b") ht
  rw [← oc.eq] at h
  simpa using h

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rubi08_04Rule004CosIntegralOverXClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (ec : IsHypergeometricCoshIntegral I F ⟨"rubi1", "CosIntegral"⟩ S Complex.I γ D)
    (env : String → ℂ) (t : ℂ) (hcs : ∀ c ∈ rubi08_04Rule004CosIntegralOverXClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_04Rule004CosIntegralOverXClosedForm.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi08_04Rule004CosIntegralOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi08_04Rule004CosIntegralOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi08_04Rule004CosIntegralOverXClosedForm.body) t := by
  simp [rubi08_04Rule004CosIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head, ec.dom_iff, ec.gamma, ec.gamma_dom, hc.head3, hc.dom3, hi, hi',
    K.pow_neg_one, K.pow_two, two_ne_zero_of_trigAndExpLaws] at hcs hF ⊢
  generalize env "b" = b at *
  refine ⟨⟨hD.mono ec.dom, hF.1.mono fun v hv => ec.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.hasDerivAt_antiderivative_coshIntegral_div Complex.I b γ (ec.ne_zero _ hD.self_of_nhds) hcs
    (ec.ln _ hD.self_of_nhds) (ec.ln _ hbt)
  rw [← ec.eq _ hbt] at h
  simpa using h

theorem rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (hc : HypergeometricPFQDerivativeLaws I F)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (ec : IsHypergeometricCoshIntegral I F ⟨"rubi1", "CosIntegral"⟩ S Complex.I γ D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate.conditions rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate.body
      rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.gt (.var "b") (.int 0)) (by simp [rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate])
  refine rubi08_04Rule004CosIntegralOverXClosedForm_result_hasDerivAt_integrand K hc hi hi' ec env t
    (fun c hc => hcs c (by
      simp only [rubi08_04Rule004CosIntegralOverXClosedForm, rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.dom_iff] at hcs hF
  generalize env "b" = b at *
  exact hF.1.mono fun v hv => (ec.pos _ v hpos hv).2

theorem Section08_04.allHeadsHaveMeaning_complex :
    AllHeadsHaveMeaning HeadSemantics.complex rubi08_04Rule003SinIntegralOverXClosedForm.heads ∧ AllHeadsHaveMeaning HeadSemantics.complex rubi08_04Rule004CosIntegralOverXClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi08_04Rule003SinIntegralOverXClosedForm.heads, rubi08_04Rule004CosIntegralOverXClosedForm.heads, Heads.sinIntegral, Heads.cosIntegral,
    Heads.hypergeometricPFQ, Heads.eulerGamma, Heads.imaginaryUnit]

theorem Section08_04.imaginaryUnit_eq_I_and_defined_of_admits {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.imaginaryUnit ∈ l)
    (hE : E.Admits HeadSemantics.complex l) :
    E.head ⟨"nums1", "i"⟩ [] = Complex.I ∧ E.headDefined ⟨"nums1", "i"⟩ [] := by
  have h := hE Heads.imaginaryUnit hl _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h
  exact ⟨(h []).1, (h []).2.2 rfl⟩

theorem Section08_04.isHypergeometricSinhIntegral_sinIntegral_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi08_04Rule003SinIntegralOverXClosedForm.heads) :
    IsHypergeometricSinhIntegral (FieldInterpretation.complex.withHeadInterpretation E) hypergeometricPFQ ⟨"rubi1", "SinIntegral"⟩
      Heads.complexSinIntegral Complex.I := by
  have h := hE Heads.sinIntegral (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    pfqLaws_hypergeometricPFQ.sinhIntegral_eq_hypergeometric Complex.hasDerivAt_exp Complex.exp_zero Complex.I_ne_zero
      (fun u => by
        rw [Complex.sin, eq_div_iff (by simp [Complex.I_ne_zero]), neg_mul, neg_mul,
          mul_comm u]
        linear_combination (Complex.exp (-(Complex.I * u)) - Complex.exp (Complex.I * u)) *
          Complex.I_sq)
      (by simp [Heads.complexSinIntegral, complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
      Heads.hasDerivAt_complexSinIntegral⟩

theorem Section08_04.isHypergeometricCoshIntegral_cosIntegral_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi08_04Rule004CosIntegralOverXClosedForm.heads) :
    IsHypergeometricCoshIntegral (FieldInterpretation.complex.withHeadInterpretation E) hypergeometricPFQ ⟨"rubi1", "CosIntegral"⟩
      Heads.complexCosIntegral Complex.I Real.eulerMascheroniConstant Complex.slitPlane := by
  have h := hE Heads.cosIntegral (.tail _ (.head _)) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.tail _ (.head _)))) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.cosIntegral, Heads.eulerGamma] at h hg
  refine ⟨.complex E, fun z => (h [z]).1, fun z => (h [z]).2, (hg []).1, (hg []).2.2 rfl,
    fun u _ => ?_⟩
  rw [Heads.complexCosIntegral, pfqLaws_hypergeometricPFQ.coshIntegral_sub_log_eq_hypergeometric (c := Complex.I)
    Complex.hasDerivAt_exp Complex.exp_zero
    (fun u => by rw [Complex.cos, neg_mul, neg_mul, mul_comm u])
    (by simp [complexSlopeIntegral, ThirdParty.LeanDLMF.primitive])
    (hasDerivAt_complexSlopeIntegral Complex.differentiable_cos)]
  rfl

theorem rubi08_04Rule003SinIntegralOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule003SinIntegralOverXClosedForm.heads rubi08_04Rule003SinIntegralOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.allHeadsHaveMeaning_complex.1, fun E hE => rubi08_04Rule003SinIntegralOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).1
    (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).2 (Section08_04.isHypergeometricSinhIntegral_sinIntegral_complex hE)⟩

theorem rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate.heads rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_04.allHeadsHaveMeaning_complex.2, fun E hE => rubi08_04Rule004CosIntegralOverXClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).1
    (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).2 (Section08_04.isHypergeometricCoshIntegral_cosIntegral_complex hE)⟩

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rubi08_04Rule004CosIntegralOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_04Rule004CosIntegralOverXClosedForm.heads rubi08_04Rule004CosIntegralOverXClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi08_04Rule004CosIntegralOverXClosedForm]) Section08_04.allHeadsHaveMeaning_complex.2
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  refine rubi08_04Rule004CosIntegralOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E)
    (.complex (.tail _ (.tail _ (.head _))) hE) (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).1
    (Section08_04.imaginaryUnit_eq_I_and_defined_of_admits (.head _) hE).2 (Section08_04.isHypergeometricCoshIntegral_cosIntegral_complex hE) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalWithPowers, rubi08_04Rule004CosIntegralOverXClosedForm] using hv (.var "x") (by simp [rubi08_04Rule004CosIntegralOverXClosedForm])

end

end OSR.Rubi
