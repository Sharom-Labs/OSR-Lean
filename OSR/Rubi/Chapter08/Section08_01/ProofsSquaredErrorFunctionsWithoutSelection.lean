module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Reductions of powers of x times squared error functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule016XPowerTimesErfSquaredReduction with
  id := "integration.rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:16"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule016XPowerTimesErfSquaredReduction.heads

theorem rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.conditions rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.body rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.result rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions, rubi08_01Rule016XPowerTimesErfSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hE.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

theorem rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads]) hE)⟩

theorem rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads, Heads.erf], fun E hE => rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule016XPowerTimesErfSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule016XPowerTimesErfSquaredReduction.heads]) hE)⟩

def rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_01Rule017XPowerTimesErfcSquaredReduction with
  id := "integration.rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:17"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads

theorem rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    (S : SignSymmetryLaws I) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.conditions rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.body rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.result rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions, rubi08_01Rule017XPowerTimesErfcSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hEc.head, hEc.dom,
    K.pow_neg_one, K.pow_two, S.rootPi, S.rootPi_ne]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hEc.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [← C.exp_neg, show -(b * t) ^ 2 = -(b ^ 2 * t ^ 2) by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  have h2 := S.rootPi_ne
  field_simp
  ring

theorem rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (SignSymmetryLaws.real E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads]) hE)⟩

theorem rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads, Heads.erfc], fun E hE => rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads
      E) (TrigAndExpLaws.complexWithHeads E) (SignSymmetryLaws.complex E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule017XPowerTimesErfcSquaredReductionWithDenominatorConditions.heads, rubi08_01Rule017XPowerTimesErfcSquaredReduction.heads]) hE)⟩

end OSR.Rubi
