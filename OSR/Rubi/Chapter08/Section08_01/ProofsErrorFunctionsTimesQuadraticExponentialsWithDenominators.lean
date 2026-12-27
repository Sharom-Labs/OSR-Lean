module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules025To048OfExpTimesPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Error functions times quadratic exponentials: denominator conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed reduction for RUBI 8.1 #37, without rule-selection tests. -/
def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction with
  id := "integration.rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:37"
  conditions := [.ne (.var "d") (.int 0)] }

noncomputable def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads

theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.conditions rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.body rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.result rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have hd : d ≠ 0 := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

theorem rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- The printed reduction for RUBI 8.1 #38, without rule-selection tests. -/
def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction with
  id := "integration.rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:38"
  conditions := [.ne (.var "d") (.int 0)] }

noncomputable def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads

theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.conditions rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.body rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.result rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have hd : d ≠ 0 := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K (-1) hF (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K (-2) hF (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [show m + -1 - 1 = m + -2 by ring] at hp
  have e1 : P.pow t (m + -1) = P.pow t (m + -2) * t := by
    rw [← K.pow_add_one _ h0]; congr 1; ring
  have e2 : P.pow t m = P.pow t (m + -2) * t ^ 2 := by
    rw [← K.pow_add_two _ h0]; congr 1; ring
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

theorem rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- The printed reduction for RUBI 8.1 #43, without rule-selection tests. -/
def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction with
  id := "integration.rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:43"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads

theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.conditions rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.body rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.result rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hE.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

theorem rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads, Heads.erf], fun E hE => rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReductionWithDenominatorConditions.heads, rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads]) hE)⟩

/-- The printed reduction for RUBI 8.1 #44, without rule-selection tests. -/
def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction with
  id := "integration.rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:44"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads

theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.conditions rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.body rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.result rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEc.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_sub C (show -a ^ 2 + c + -(2 * a * b * t) + (d + -b ^ 2) * t ^ 2 =
    c + d * t ^ 2 - (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

theorem rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReductionWithDenominatorConditions.heads, rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads]) hE)⟩

/-- The printed reduction for RUBI 8.1 #45, without rule-selection tests. -/
def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction with
  id := "integration.rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:45"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads

omit [CharZero 𝕜] in
theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.conditions rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.body rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.result rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEi.head, hEi.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, S.rootPi, S.rootPi_ne, S.pi_ne, C.exp_ne, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h0 : t ≠ 0 := K.ne_zero _ _ hF.self_of_nhds
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have h2 := eventually_pow_defined_of_int_shift K 2 hF (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have e1 : P.pow t (m + 1) = P.pow t m * t := K.pow_add_one _ h0
  have e2 : P.pow t (m + 2) = P.pow t m * t ^ 2 := K.pow_add_two _ h0
  have hg := hEi.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  have he := exp_comp C (hasDerivAt_add_mul_sq (a := c) (b := d) (t := t))
  refine ⟨⟨h1, h2⟩, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  rw [e1, e2, exp_of_add C (show a ^ 2 + c + 2 * a * b * t + (b ^ 2 + d) * t ^ 2 =
    c + d * t ^ 2 + (a + b * t) ^ 2 by ring)]
  have h2 := S.rootPi_ne
  have h3 := C.exp_ne ((a + b * t) ^ 2)
  field_simp
  ring

theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

theorem rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads, Heads.erfi], fun E hE => rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReductionWithDenominatorConditions.heads, rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads]) hE)⟩

end OSR.Rubi
