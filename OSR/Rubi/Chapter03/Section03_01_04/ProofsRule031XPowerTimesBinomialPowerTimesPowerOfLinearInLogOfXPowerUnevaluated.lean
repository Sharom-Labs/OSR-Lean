module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRule031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
