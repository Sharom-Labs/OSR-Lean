module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules007To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.5.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated.heads rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated.heads rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated.heads rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated.heads rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.heads rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.heads rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.heads rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.heads rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
