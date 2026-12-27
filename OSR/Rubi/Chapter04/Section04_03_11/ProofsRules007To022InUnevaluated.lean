module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules007To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated.heads rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated.heads rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated.heads rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated.heads rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.heads rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.heads rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.heads rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.heads rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
