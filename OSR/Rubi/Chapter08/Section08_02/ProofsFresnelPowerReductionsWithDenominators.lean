module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules001To018OfPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.HypergeometricIntegrals

@[expose] public section
noncomputable section

/-! # Power reductions for Fresnel integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed formula for RUBI 8.2 #11, without order and frequency-selection tests. -/
def rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions : CalculusRule := { rubi08_02Rule011LinearPowerTimesFresnelSReduction with
  id := "integration.rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:11"
  conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads

theorem rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.conditions rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.body rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.result rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions, rubi08_02Rule011LinearPowerTimesFresnelSReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hd, hm⟩ := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

theorem rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads]) hE)⟩

theorem rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule011LinearPowerTimesFresnelSReductionWithDenominatorConditions.heads, rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #12, without order and frequency-selection tests. -/
def rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions : CalculusRule := { rubi08_02Rule012LinearPowerTimesFresnelCReduction with
  id := "integration.rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:12"
  conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads

theorem rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.conditions rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.body rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.result rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions, rubi08_02Rule012LinearPowerTimesFresnelCReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hd, hm⟩ := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_affine_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

theorem rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads]) hE)⟩

theorem rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule012LinearPowerTimesFresnelCReductionWithDenominatorConditions.heads, rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #13, without order and frequency-selection tests. -/
def rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_02Rule013XPowerTimesFresnelSSquaredReduction with
  id := "integration.rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:13"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads

theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.conditions rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.body rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.result rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hS.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads]) hE)⟩

theorem rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads, Heads.fresnelS], fun E hE => rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule013XPowerTimesFresnelSSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #14, without order and frequency-selection tests. -/
def rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions : CalculusRule := { rubi08_02Rule014XPowerTimesFresnelCSquaredReduction with
  id := "integration.rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:14"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads

theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.conditions rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.body rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.result rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_neg_one, K.pow_two, pow_four_of_powerDerivativeLaws K, two_ne_zero_of_trigAndExpLaws]
    at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm : m + 1 ≠ 0 := hcs
  have h1 := eventually_pow_defined_of_int_shift K 1 hF (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; rfl)
  have hp := K.hasDerivAt_pow_sub_one h1.self_of_nhds
  rw [add_sub_cancel_right] at hp
  have hg := hC.comp (hasDerivAt_const_mul_self (b := b) (t := t))
  beta_reduce at hg
  rw [show I.pi * 2⁻¹ * (b * t) ^ 2 = I.pi * 2⁻¹ * b ^ 2 * t ^ 2 by ring] at hg
  refine ⟨h1, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  deriv_sum
  field_simp
  ring

theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads]) hE)⟩

theorem rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads, Heads.fresnelC], fun E hE => rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule014XPowerTimesFresnelCSquaredReductionWithDenominatorConditions.heads, rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads]) hE)⟩

end OSR.Rubi
