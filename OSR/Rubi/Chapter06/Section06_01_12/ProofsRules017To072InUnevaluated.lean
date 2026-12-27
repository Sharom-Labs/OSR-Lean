module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules017To072
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
