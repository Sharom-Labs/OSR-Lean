module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_04.StatedRules003To004
public import OSR.Toolkit.RealLogarithmicIntegralParts
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real logarithmic integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology
open RealLogarithmicIntegralParts (chart z x)

/-- Use a real log of the absolute value in the integration-by-parts formula. -/
def rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts : CalculusRule :=
  { chart rubi08_04Rule003SinIntegralOverXClosedForm ⟨"rubi1", "SinIntegral"⟩ (.app2 .mul (.app1 .sin z) (.pow x (.int (-1)))) with
    id := "integration.rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts" }

def rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts.heads : List HeadSemantics := [Heads.sinIntegral]

theorem rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts_holds_real :
    rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts.HoldsForAllExponentsWithHeads rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts.heads .real := by
  refine ⟨by simp [rubi08_04Rule003SinIntegralOverXClosedFormRealLogParts.heads, AllHeadsHaveMeaning, Heads.sinIntegral], ?_⟩
  intro E hE
  have L := Section08_04.sinIntegral_derivativeLaws_real hE
  refine RealLogarithmicIntegralParts.holds E rfl rfl L.head L.dom ?_
  intro env t ht hn
  obtain ⟨k, hk, he⟩ := L.deriv _ ht
  have hu := ((hasDerivAt_id' t).const_mul (env "b")).congr_deriv (mul_one _)
  refine ⟨?_, ?_⟩
  · simp [z, x, RealLogarithmicIntegralParts.mul, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
      intValue_real_neg_one, RealPowerIsDefined, hn]
  · refine (hk.comp t hu).congr_deriv ?_
    simp [z, x, RealLogarithmicIntegralParts.mul, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, realWithHeads_pow, Real.rpow_neg_one]
    change k * (env "b" * t) = Real.sin (env "b" * t) at he
    field_simp
    linear_combination he

/-- Use a real log of the absolute value in the integration-by-parts formula. -/
def rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts : CalculusRule :=
  { chart rubi08_04Rule004CosIntegralOverXClosedForm ⟨"rubi1", "CosIntegral"⟩ (.app2 .mul (.app1 .cos z) (.pow x (.int (-1)))) with
    id := "integration.rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts" }

def rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts.heads : List HeadSemantics := [Heads.cosIntegral]

theorem rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts_holds_real :
    rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts.HoldsForAllExponentsWithHeads rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts.heads .real := by
  refine ⟨by simp [rubi08_04Rule004CosIntegralOverXClosedFormRealLogParts.heads, AllHeadsHaveMeaning, Heads.cosIntegral], ?_⟩
  intro E hE
  have L := Section08_04.cosIntegral_derivativeLaws_real hE
  refine RealLogarithmicIntegralParts.holds E rfl rfl L.head L.dom ?_
  intro env t ht hn
  obtain ⟨k, hk, he⟩ := L.deriv _ ht
  have hu := ((hasDerivAt_id' t).const_mul (env "b")).congr_deriv (mul_one _)
  refine ⟨?_, ?_⟩
  · simp [z, x, RealLogarithmicIntegralParts.mul, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
      intValue_real_neg_one, RealPowerIsDefined, hn]
  · refine (hk.comp t hu).congr_deriv ?_
    simp [z, x, RealLogarithmicIntegralParts.mul, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, realWithHeads_pow, Real.rpow_neg_one]
    change k * (env "b" * t) = Real.cos (env "b" * t) at he
    field_simp
    linear_combination he

end OSR.Rubi
