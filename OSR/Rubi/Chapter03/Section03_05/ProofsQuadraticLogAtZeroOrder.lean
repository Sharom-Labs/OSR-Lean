module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Pull a zero-order logarithm out of a quadratic-denominator integral -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `n = 0` there is no logarithmic derivative term and no logarithmic cut test. -/
def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder : CalculusRule :=
  { rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction with
    id := "integration.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder"
    shape := .antiderivRec
    result := .app2 .mul (.app1 .ln (.var "c")) (.var "I1")
    integrals := [("I1", .pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x")))
      (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1)))]
    offCutComplex := []
    description := "Pull the constant Log[c] out of the quadratic-denominator integral"
    conditions := [.eq (.var "n") (.int 0)] }

private theorem holds_quadratic_log_zero_order {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder.HoldsAwayFromExcludedPointsWithPowers I P := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder,
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction,
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts] at hc hF ⊢
  read_rule at hc hF ⊢
  have h (v : 𝕜) : P.pow v (env "n") = 1 := by
    rw [show env "n" = 0 from by tauto]
    simpa using L.pow.pow_int v 0
  simp only [h, mul_one] at hF ⊢
  simpa [assignmentWithIntegrals, exprValue] using
    (show _ ∧ _ from ⟨hF.2, hF.1.2⟩)

theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder_holds_real :
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder.HoldsForAllExponents .real :=
  holds_quadratic_log_zero_order .real

theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder_holds_complex :
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds_quadratic_log_zero_order .complex

/-- At `c = -2`, `n = 0`, and `P = Q = 1+x²`, the source is
`Log[-2]/(1+x²)`, a nonconstant integrand near `x = 1`. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder_instance
    (E : HeadInterpretation ℂ) :
    let env : String → ℂ := fun s => if s = "n" ∨ s = "Px1" ∨ s = "Qx1" then 0 else if s = "c" then -2 else 1
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update env "x" x) r.body := by
  simp only [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsZeroOrder,
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsNonconstantFunction,
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts]
  refine ⟨?_, ?_⟩
  · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · have h := continuousAt_id (x := (1 : ℂ))
    filter_upwards [((h.pow 2).const_add 1).eventually_ne
      (by norm_num : 1 + (1 : ℂ)^2 ≠ 0)] with x hq
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_natCast,
      Complex.cpow_zero, Function.update]
    have h0 : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by norm_num⟩
    exact ⟨.inr ⟨hq, h0⟩, .inl hq⟩

end OSR.Rubi
