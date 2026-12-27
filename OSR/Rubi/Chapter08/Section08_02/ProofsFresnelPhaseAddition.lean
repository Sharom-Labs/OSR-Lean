module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Nontrivial phase addition in Fresnel integrands -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed formula for RUBI 8.2 #25, without order and frequency-selection tests. -/
def rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase : CalculusRule := { rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion with
  id := "integration.rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:25"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads : List HeadSemantics := rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads

theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.conditions rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.body rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.result rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.integrals := by
  intro env _ t _
  simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_two]
  generalize env "c" = c, env "d" = d, env "b" = b
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

theorem rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #26, without order and frequency-selection tests. -/
def rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase : CalculusRule := { rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion with
  id := "integration.rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:26"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads : List HeadSemantics := rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads

theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.conditions rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.body rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.result rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.integrals := by
  intro env _ t _
  simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_two]
  generalize env "c" = c, env "d" = d, env "b" = b
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

theorem rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #31, without order and frequency-selection tests. -/
def rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase : CalculusRule := { rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion with
  id := "integration.rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:31"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads : List HeadSemantics := rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads

theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    {G : 𝕜 → 𝕜} (hS : FresnelSHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.conditions rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.body rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.result rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.integrals := by
  intro env _ t _
  simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hS.head, hS.dom,
    K.pow_two]
  generalize env "c" = c, env "d" = d, env "b" = b
  intro Φ H1 H2
  deriv_sum
  rw [C.cos_add]
  ring

theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

theorem rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads, Heads.fresnelS], fun E hE => rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (FresnelSHeadHasItsMeaning.complex (by simp [rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansionWithNonzeroPhase.heads, rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads]) hE)⟩

/-- The printed formula for RUBI 8.2 #32, without order and frequency-selection tests. -/
def rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase : CalculusRule := { rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion with
  id := "integration.rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase"
  legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:32"
  conditions := [.ne (.var "c") (.int 0)] }

noncomputable def rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads : List HeadSemantics := rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads

theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I)
    {G : 𝕜 → 𝕜} (hC : FresnelCHeadHasItsMeaning I G) :
    ReductionHoldsForAllExponents I P "x" rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.conditions rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.body rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.result rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.integrals := by
  intro env _ t _
  simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hC.head, hC.dom,
    K.pow_two]
  generalize env "c" = c, env "d" = d, env "b" = b
  intro Φ H1 H2
  deriv_sum
  rw [C.sin_add]
  ring

theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

theorem rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads, Heads.fresnelC], fun E hE => rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    (FresnelCHeadHasItsMeaning.complex (by simp [rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansionWithNonzeroPhase.heads, rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads]) hE)⟩

end OSR.Rubi
