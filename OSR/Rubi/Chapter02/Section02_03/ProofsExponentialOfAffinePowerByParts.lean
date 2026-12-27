module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Toolkit.ExponentialBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Integration by parts for an exponential of a power of an affine term -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integration by parts needs the written slope divisor and logarithm, not a selection test on `n`. -/
def rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule012ExpOfBinomialInLinearReduction with
  id := "integration.rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "d") (.int 0), .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.conditions
      rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.body
      rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.result rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions, rubi02_03Rule012ExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hd, hL⟩ := hcs
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hp := B.hasDerivAt_pow_comp C (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a) hU
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_const_add_mul_variable c d t).mul hp).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule012ExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩


/-- Integration by parts needs the written slope divisor and logarithm, not a selection test on `n`. -/
def rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions : CalculusRule := { rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy with
  id := "integration.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.var "d") (.int 0), .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.conditions
      rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.body
      rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.result rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions, rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hd, hL⟩ := hcs
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hp := B.hasDerivAt_pow_comp C (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a) hU
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_const_add_mul_variable c d t).mul hp).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule012ExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

end OSR.Rubi
