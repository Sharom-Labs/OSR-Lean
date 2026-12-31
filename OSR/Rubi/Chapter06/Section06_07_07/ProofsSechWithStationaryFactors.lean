module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! The integer-order formula can have a zero exterior rate on a constant source. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sechZeroRateSample {K : Type} [OfNat K 1] [OfNat K 0] (s : String) : K :=
  if s = "F" then 1 else 0

/-- The release rule imposes only an integer order after the independence tests. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted : CalculusRule :=
  { rubi06_07_07Rule021ExpTimesSechPowerClosedForm with
    id := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.id ++ "AsPrinted"
    conditions := [.int (.var "n")]
    offCutComplex := [] }

noncomputable def rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads

local macro "zero_sech_rate" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, sechZeroRateSample, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted,
    rubi06_07_07Rule021ExpTimesSechPowerClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, FieldInterpretation.complex,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, PowerExtension.real, PowerExtension.complex,
    Function.update, intValue?_eq_some_iff, Real.log_exp, Complex.log_exp, Complex.cpow_def_of_ne_zero])

/-- At `F=1` and all other parameters zero, the written result divides by zero while the source is constant. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  change rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted)
    rfl (sechZeroRateSample (K := ℝ)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
    subst c
    zero_sech_rate [show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩]
  · exact Filter.Eventually.of_forall fun v => by
      zero_sech_rate [RealFunctions.sech, Real.rpow_zero]
  · zero_sech_rate [Real.rpow_zero, Real.rpow_neg_one]

/-- At `F=1` and all other parameters zero, the written result divides by zero while the source is constant. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted)
    rfl (sechZeroRateSample (K := ℂ)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted] at hc
    subst c
    zero_sech_rate [show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩]
  · exact Filter.Eventually.of_forall fun v => by
      zero_sech_rate [ComplexFunctions.sech, Complex.mem_slitPlane_iff]
  · zero_sech_rate [Complex.cpow_neg_one]


/-- The integral divides by the rate of the weight only when that rate is nonzero. -/
def sechExponentialRate : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))

/-- Either the hyperbolic angle is fixed, or its power is the zeroth power. -/
def stationarySech : Condition := .or (.eq (.var "e") (.int 0)) (.eq (.var "n") (.int 0))

/-- With the hyperbolic factor fixed, integrate the exponential weight by its rate. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight : CalculusRule :=
  { rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted with
    id := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.id ++ "WithStationarySechAndVaryingWeight"
    conditions := rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.conditions ++ [stationarySech, .ne sechExponentialRate (.int 0)]
    result := .app2 .mul rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.body (.pow sechExponentialRate (.int (-1))) }

private theorem stationary_sech_varying_weight_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (hzero : ∀ u, P.pow u 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight.conditions rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight.body rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight.result := by
  intro env hc t hD
  have hs := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hr := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, stationarySech, sechExponentialRate] at hs hr
  have hF := (A.const_base (env "F") (env "c" * (env "a" + env "b" * t)) hr.1).comp t
    ((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).const_mul (env "c"))
  have h (W : K) := (hF.mul_const W).mul_const ((I.ln (env "F"))⁻¹ * ((env "c")⁻¹ * (env "b")⁻¹))
  have hDiff (W : K) : HasDerivAt (fun x => (P.pow (env "F") (env "c" * (env "a" + env "b" * x)) * W) *
      ((I.ln (env "F"))⁻¹ * ((env "c")⁻¹ * (env "b")⁻¹))) (P.pow (env "F") (env "c" * (env "a" + env "b" * t)) * W) t := by
    refine (h W).congr_deriv ?_
    have hb := hr.2.1.1
    have hc := hr.2.1.2
    have hln := hr.2.2
    field_simp
  constructor
  · simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, sechExponentialRate, DefinedWithPowers,
      evalWithPowers, Function.update, hr.1, hr.2] using hD
  · rcases hs with he | hn
    · simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, sechExponentialRate, evalWithPowers, Function.update,
        he, L.pow_neg_one] using hDiff (P.pow (I.fn .sech (env "d")) (env "n"))
    · simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, sechExponentialRate, evalWithPowers, Function.update,
        hn, hzero, L.pow_neg_one] using hDiff 1

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight_holds_real : rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight.HoldsForAllExponents .real :=
  stationary_sech_varying_weight_holds PowerDerivativeLaws.real PowerAlgebraLaws.real Real.rpow_zero

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight_holds_complex : rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndVaryingWeight.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    (stationary_sech_varying_weight_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex Complex.cpow_zero) (by decide)

/-- When both factors are stationary, the primitive is `x` times the source. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight : CalculusRule :=
  { rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted with
    id := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.id ++ "WithStationarySechAndConstantWeight"
    conditions := rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.conditions ++ [stationarySech,
      .or (.eq (.var "b") (.int 0)) (.or (.eq (.var "c") (.int 0)) (.eq (.var "F") (.int 1)))]
    result := .app2 .mul (.var "x") rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted.body }

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight_holds_real : rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.HoldsForAllExponents .real := by
  change rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc w t
    have hs := hc _ (List.mem_of_getElem? (i := 1) rfl)
    have hz := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers, stationarySech] at hs hz
    rcases hs with he | hn <;> rcases hz with hb | hc | hF <;>
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, Function.update,
        FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, *]
  · intro env t
    simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, Function.update]

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight_holds_complex : rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.HoldsForAllExponents .complex := by
  change rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc w t
    have hs := hc _ (List.mem_of_getElem? (i := 1) rfl)
    have hz := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers, stationarySech] at hs hz
    rcases hs with he | hn <;> rcases hz with hb | hc | hF <;>
      simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, Function.update,
        FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, *]
  · intro env t
    simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormWithStationarySechAndConstantWeight, rubi06_07_07Rule021ExpTimesSechPowerClosedFormAsPrinted, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, Function.update]

end OSR.Rubi
