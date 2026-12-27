module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Toolkit.ExponentialBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Exponential
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction with
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf0, hm, hL⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf0])⟩, hL, Or.inl (by simp [hm, hf0])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (B.hasDerivAt_pow_comp C (((hasDerivAt_linear_sq c d t).const_mul b).const_add a) hU)).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.heads]) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_off_all_cuts

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions : CalculusRule := { rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy with
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf0, hm, hL⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf0])⟩, hL, Or.inl (by simp [hm, hf0])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (B.hasDerivAt_pow_comp C (((hasDerivAt_linear_sq c d t).const_mul b).const_add a) hU)).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions.heads]) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyWithDenominatorConditions_holds_off_all_cuts

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction with
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hf0, hm, hL⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf0])⟩, hL, Or.inl (by simp [hm, hf0])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (B.hasDerivAt_pow_comp C (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a) hU)).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions : CalculusRule := { rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy with
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hf0, hm, hL⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf0])⟩, hL, Or.inl (by simp [hm, hf0])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (B.hasDerivAt_pow_comp C (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a) hU)).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction with
  id := "integration.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.conditions
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.body
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions, rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf0, hm, hL⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((hasDerivAt_const_add_mul_variable c d t).inv hC0).const_mul b).const_add a
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf0])⟩, hL, Or.inl (by simp [hm, hf0])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (B.hasDerivAt_pow_comp C hE hU)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The printed integration by parts with only the denominator and logarithm conditions. -/
def rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction with
  id := "integration.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "h") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.conditions
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.body
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions, rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hh0, hm, hL⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((hasDerivAt_const_add_mul_variable a b t).const_mul f).mul
    ((hasDerivAt_const_add_mul_variable c d t).inv hC0)).const_add e
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hh0])⟩, hL, Or.inl (by simp [hm, hh0])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (B.hasDerivAt_pow_comp C hE hU)).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.heads rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.heads rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

end OSR.Rubi
