module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.RealLogarithmicIntegralParts
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real logarithmic integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology
open RealLogarithmicIntegralParts (chart z x)

/-- Use a real log of the absolute value in the integration-by-parts formula. -/
def rubi08_02Rule007FresnelSOverXExpansionRealLogParts : CalculusRule :=
  { chart rubi08_02Rule007FresnelSOverXExpansion ⟨"rubi1", "FresnelS"⟩ (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow z (.int 2))))) with
    id := "integration.rubi08_02Rule007FresnelSOverXExpansionRealLogParts" }

def rubi08_02Rule007FresnelSOverXExpansionRealLogParts.heads : List HeadSemantics := [Heads.fresnelS]

theorem rubi08_02Rule007FresnelSOverXExpansionRealLogParts_holds_real :
    rubi08_02Rule007FresnelSOverXExpansionRealLogParts.HoldsForAllExponentsWithHeads rubi08_02Rule007FresnelSOverXExpansionRealLogParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule007FresnelSOverXExpansionRealLogParts.heads, AllHeadsHaveMeaning, Heads.fresnelS], ?_⟩
  intro E hE
  have L := FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule007FresnelSOverXExpansionRealLogParts.heads]) hE
  refine RealLogarithmicIntegralParts.holds E rfl rfl L.head
    (fun u => iff_of_true (L.dom u) trivial) ?_
  intro env t _ _
  simp [z, x, RealLogarithmicIntegralParts.mul, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    intValue_real_neg_one, intValue_real_two, Real.rpow_neg_one, Real.rpow_two, mul_comm]
  simpa [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_comm, mul_left_comm,
    mul_assoc] using L.comp (((hasDerivAt_id' t).const_mul (env "b")).congr_deriv (mul_one _))

/-- Use a real log of the absolute value in the integration-by-parts formula. -/
def rubi08_02Rule008FresnelCOverXExpansionRealLogParts : CalculusRule :=
  { chart rubi08_02Rule008FresnelCOverXExpansion ⟨"rubi1", "FresnelC"⟩ (.app2 .mul (.var "b") (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow z (.int 2))))) with
    id := "integration.rubi08_02Rule008FresnelCOverXExpansionRealLogParts" }

def rubi08_02Rule008FresnelCOverXExpansionRealLogParts.heads : List HeadSemantics := [Heads.fresnelC]

theorem rubi08_02Rule008FresnelCOverXExpansionRealLogParts_holds_real :
    rubi08_02Rule008FresnelCOverXExpansionRealLogParts.HoldsForAllExponentsWithHeads rubi08_02Rule008FresnelCOverXExpansionRealLogParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule008FresnelCOverXExpansionRealLogParts.heads, AllHeadsHaveMeaning, Heads.fresnelC], ?_⟩
  intro E hE
  have L := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule008FresnelCOverXExpansionRealLogParts.heads]) hE
  refine RealLogarithmicIntegralParts.holds E rfl rfl L.head
    (fun u => iff_of_true (L.dom u) trivial) ?_
  intro env t _ _
  simp [z, x, RealLogarithmicIntegralParts.mul, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    intValue_real_neg_one, intValue_real_two, Real.rpow_neg_one, Real.rpow_two, mul_comm]
  simpa [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_comm, mul_left_comm,
    mul_assoc] using L.comp (((hasDerivAt_id' t).const_mul (env "b")).congr_deriv (mul_one _))

end OSR.Rubi
