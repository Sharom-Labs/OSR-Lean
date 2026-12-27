module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules007To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated.heads rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated.heads rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated.heads rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated.heads rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.heads rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.heads rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.heads rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.heads rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
