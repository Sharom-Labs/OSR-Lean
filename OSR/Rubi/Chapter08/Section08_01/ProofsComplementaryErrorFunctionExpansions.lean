module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules025To048OfExpTimesPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section


/-! # Complementary error function expansions without rule-selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed expansion for RUBI 8.1 #29, without rule-selection tests. -/
def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection : CalculusRule := { rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion with
  id := "integration.rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:29"
  conditions := [] }

noncomputable def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads

theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hEc : ErfcHeadHasItsMeaning I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.conditions rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.body rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.result rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hEc.head, hEc.dom,
    K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (fun _ => rfl)⟩

theorem rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansionWithoutSelection.heads, rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads]) hE) (fun _ => rfl)⟩

/-- The printed expansion for RUBI 8.1 #41, without rule-selection tests. -/
def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection : CalculusRule := { rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion with
  id := "integration.rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:41"
  conditions := [] }

noncomputable def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads : List HeadSemantics := rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads

theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) {G0 G1 : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G0) (hEc : ErfcHeadHasItsMeaning I G1)
    (hs : ∀ z, G1 z = 1 - G0 z) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.conditions rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.body rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.result rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, hE.head, hE.dom, hEc.head, hEc.dom,
    K.pow_neg_one, K.pow_two]
    at hF ⊢
  generalize env "c" = c, env "d" = d, env "b" = b at *
  refine ⟨hF, ?_⟩
  intro Φ H1 H2
  deriv_sum
  rw [hs]
  ring

theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (fun _ => rfl)⟩

theorem rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads, Heads.erf, Heads.erfc], fun E hE => rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansionWithoutSelection.heads, rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads]) hE) (fun _ => rfl)⟩

end OSR.Rubi
