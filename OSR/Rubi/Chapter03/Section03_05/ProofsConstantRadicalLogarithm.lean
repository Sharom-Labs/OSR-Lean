module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

/-! # The constant logarithm of an affine function plus a square root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def constantRadicalLogConditions : List Condition :=
  [.eq (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.var "c")) (.int 0)]

private theorem constant_radical_log_arg (a c d e f : ℂ) (he : e = 0) (hfc : f = 0 ∨ c = 0) (v : ℂ) :
    d + e * v + f * ComplexFunctions.sqrt (a + c * v ^ 2) = d + f * ComplexFunctions.sqrt a := by
  rcases hfc with hf | hc <;> simp [he, *]

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm"
    shape := .antideriv
    conditions := constantRadicalLogConditions
    result := .app2 .mul (.var "x") rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.body
    integrals := []
    offCutComplex := []
    description := "Integrate a constant logarithm without a logarithm cut" }

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, constantRadicalLogConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨he, hfc⟩ := hc
  have hU := constant_radical_log_arg (env "a") (env "c") (env "d") (env "e") (env "f") he hfc
  simp only [show FieldInterpretation.complex.ln = Complex.log from rfl,
    show ∀ u, FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u from fun _ => rfl] at hF ⊢
  refine ⟨hF, ?_⟩
  rw [hU t]
  have hD := (hasDerivAt_id' t).mul_const (Complex.log (env "d" + env "f" * ComplexFunctions.sqrt (env "a")))
  rw [one_mul] at hD
  refine hD.congr_of_eventuallyEq (.of_forall fun v => ?_)
  dsimp only
  rw [hU v]

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_complex :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm"
    legacyId := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.legacyId
    provenance := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.provenance }

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm_holds_complex :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm : CalculusRule :=
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm"
    shape := .antideriv
    conditions := constantRadicalLogConditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.body) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))
    integrals := []
    offCutComplex := []
    description := "Integrate a constant logarithm without a logarithm cut" }

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, constantRadicalLogConditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨he, hfc, hm⟩ := hc
  have hU := constant_radical_log_arg (env "a") (env "c") (env "d") (env "e") (env "f") he hfc
  simp only [show FieldInterpretation.complex.ln = Complex.log from rfl,
    show ∀ u, FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u from fun _ => rfl] at hF ⊢
  refine ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hm⟩), ?_⟩
  let W : ℂ → ℂ := fun v => PowerExtension.complex.pow (env "g" * v) (env "m")
  have ht := hF.self_of_nhds.1
  have hgt := K.ne_zero _ _ ht
  have hW := K.hasDerivAt_affine_pow_div (a := 0) (b := env "g") (t := t) (p := env "m") (by simpa using ht)
  simp only [zero_add] at hW
  change HasDerivAt W _ t at hW
  have hV : HasDerivAt (fun v => v * W v * (env "m" + 1)⁻¹) (W t) t := by
    refine (((hasDerivAt_id' t).fun_mul hW).mul_const _).congr_deriv ?_
    simp only [← show W t = PowerExtension.complex.pow (env "g" * t) (env "m") from rfl]
    field_simp [left_ne_zero_of_mul hgt, right_ne_zero_of_mul hgt, hm]
    ring
  rw [hU t]
  refine (hV.mul_const _).congr_of_eventuallyEq (.of_forall fun v => ?_)
  dsimp only
  rw [hU v]
  dsimp [W]
  ring

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_complex :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm : CalculusRule :=
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm"
    legacyId := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.legacyId
    provenance := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.provenance }

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm_holds_complex :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_holds_off_all_cuts

def constantRadicalLogSample (k : String) : ℂ :=
  if k = "a" ∨ k = "c" ∨ k = "e" then 0 else if k = "d" then -1 else 1

def ConstantRadicalLogInstance (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex constantRadicalLogSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update constantRadicalLogSample "x" 1) r.body

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_instance : ConstantRadicalLogInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm := by
  norm_num [ConstantRadicalLogInstance, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, constantRadicalLogSample,
    constantRadicalLogConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt, intValue?_eq_some_iff,
    Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm_instance : ConstantRadicalLogInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm :=
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_instance

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_instance : ConstantRadicalLogInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm := by
  norm_num [ConstantRadicalLogInstance, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, constantRadicalLogSample,
    constantRadicalLogConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt, intValue?_eq_some_iff,
    Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm_instance : ConstantRadicalLogInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyConstantRadicalLogarithm :=
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionConstantRadicalLogarithm_instance

end OSR.Rubi
