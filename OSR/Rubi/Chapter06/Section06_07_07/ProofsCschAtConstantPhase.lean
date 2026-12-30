module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.ConstantPrimitive

@[expose] public section

/-! Integrate the weighted cosecant when its hyperbolic phase is stationary. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The logarithmic derivative of the exponential weight. -/
def cschWeightRate : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))

/-- Divide the integrand by the exponential weight's nonzero rate. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight : CalculusRule :=
  { rubi06_07_07Rule022ExpTimesCschPowerClosedForm with
    id := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.id ++ "AtConstantPhaseWithVaryingWeight"
    conditions := [.int (.var "n"), .eq (.var "e") (.int 0), .ne cschWeightRate (.int 0)]
    result := .app2 .mul rubi06_07_07Rule022ExpTimesCschPowerClosedForm.body (.pow cschWeightRate (.int (-1))) }

private theorem csch_constant_phase_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight.conditions rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight.body rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight.result := by
  intro env hc t hD
  have he := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hr := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, cschWeightRate] at he hr
  simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, cschWeightRate, DefinedWithPowers, evalWithPowers,
    Function.update, he, hr.1, hr.2, L.pow_neg_one] at hD ⊢
  refine ⟨hD, ?_⟩
  have h := (A.const_base (env "F") (env "c" * (env "a" + env "b" * t)) hr.1).comp t
    ((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).const_mul (env "c"))
  have h' := ((h.mul_const (P.pow (I.fn .csch (env "d")) (env "n"))).mul_const
    ((I.ln (env "F"))⁻¹ * ((env "c")⁻¹ * (env "b")⁻¹)))
  refine h'.congr_deriv ?_
  have hb := hr.2.1.1
  have hc := hr.2.1.2
  have hln := hr.2.2
  field_simp

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight_holds_real : rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight.HoldsForAllExponents .real :=
  csch_constant_phase_holds PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight_holds_complex : rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithVaryingWeight.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    (csch_constant_phase_holds PowerDerivativeLaws.complex PowerAlgebraLaws.complex) (by decide)

/-- With both rates stationary, multiply the unaltered source by `x`. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight : CalculusRule :=
  { rubi06_07_07Rule022ExpTimesCschPowerClosedForm with
    id := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.id ++ "AtConstantPhaseWithConstantWeight"
    conditions := [.int (.var "n"), .eq (.var "e") (.int 0),
      .or (.eq (.var "b") (.int 0)) (.or (.eq (.var "c") (.int 0)) (.eq (.var "F") (.int 1)))]
    result := .app2 .mul (.var "x") rubi06_07_07Rule022ExpTimesCschPowerClosedForm.body }

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight_holds_real : rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.HoldsForAllExponents .real := by
  change rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have he := hc _ (List.mem_of_getElem? (i := 1) rfl)
    have hz := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at he hz
    rcases hz with hb | hc | hF <;>
      simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, Function.update, he, *]
  · intro env v
    simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, evalWithPowers, Function.update]

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight_holds_complex : rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.HoldsForAllExponents .complex := by
  change rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have he := hc _ (List.mem_of_getElem? (i := 1) rfl)
    have hz := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at he hz
    rcases hz with hb | hc | hF <;>
      simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, evalWithPowers, FieldInterpretation.complex,
        PowerExtension.complex, Function.update, he, *]
  · intro env v
    simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtConstantPhaseWithConstantWeight, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, evalWithPowers, Function.update]

end OSR.Rubi
