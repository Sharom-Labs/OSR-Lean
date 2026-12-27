module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules023To080
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
