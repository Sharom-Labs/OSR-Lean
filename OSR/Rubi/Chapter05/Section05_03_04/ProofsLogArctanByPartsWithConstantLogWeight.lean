module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Integration by parts with a constant logarithmic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight : CalculusRule := { rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:158"
  offCutComplex := []
  conditions := [.or (.eq (.var "e") (.int 0)) (.eq (.var "g") (.int 0))] }

def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads : List HeadSemantics := []

theorem rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads], fun E _ => ?_⟩
  intro env hc t hn Φ hΦ
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hΦ ⊢
  simp only [rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts] at hn
  have hc' : env "e" = 0 ∨ env "g" = 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv ⊢
    exact Or.inl hv.1.2
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simpa +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using hv.1.2
  · have h1 := hΦ.1
    simp +decide [evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h1 ⊢
    rcases hc' with he | hg
    · simpa [he, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d")
    · simpa [hg, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d" + env "e" * Complex.log (env "f"))

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight : CalculusRule := { rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:159"
  offCutComplex := []
  conditions := [.or (.eq (.var "e") (.int 0)) (.eq (.var "g") (.int 0))] }

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads : List HeadSemantics := []

theorem rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads], fun E _ => ?_⟩
  intro env hc t hn Φ hΦ
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hΦ ⊢
  simp only [rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts] at hn
  have hc' : env "e" = 0 ∨ env "g" = 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv ⊢
    exact Or.inl hv.1.2
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simpa +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using hv.1.2
  · have h1 := hΦ.1
    simp +decide [evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h1 ⊢
    rcases hc' with he | hg
    · simpa [he, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d")
    · simpa [hg, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d" + env "e" * Complex.log (env "f"))

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight : CalculusRule := { rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:160"
  offCutComplex := []
  conditions := [.or (.eq (.var "e") (.int 0)) (.eq (.var "g") (.int 0))] }

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight.heads], fun E _ => ?_⟩
  intro env hc t hn Φ hΦ
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hΦ ⊢
  simp only [rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithConstantLogWeight, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts] at hn
  have hc' : env "e" = 0 ∨ env "g" = 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv ⊢
    exact Or.inl hv.1.2
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simpa +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using hv.1.2
  · have h1 := hΦ.1
    simp +decide [evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h1 ⊢
    rcases hc' with he | hg
    · simpa [he, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d")
    · simpa [hg, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d" + env "e" * Complex.log (env "f"))

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight : CalculusRule := { rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:161"
  offCutComplex := []
  conditions := [.or (.eq (.var "e") (.int 0)) (.eq (.var "g") (.int 0))] }

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight.heads], fun E _ => ?_⟩
  intro env hc t hn Φ hΦ
  have K := PowerDerivativeLaws.complexWithHeads E
  simp only [rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hΦ ⊢
  simp only [rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithConstantLogWeight, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts] at hn
  have hc' : env "e" = 0 ∨ env "g" = 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simp +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hv ⊢
    exact Or.inl hv.1.2
  · filter_upwards [hn] with v hv
    simp only [DefinedWithPowers] at hv ⊢
    simpa +decide [DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using hv.1.2
  · have h1 := hΦ.1
    simp +decide [evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h1 ⊢
    rcases hc' with he | hg
    · simpa [he, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d")
    · simpa [hg, mul_assoc, mul_comm, mul_left_comm] using h1.const_mul (env "d" + env "e" * Complex.log (env "f"))

end OSR.Rubi
