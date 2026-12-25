module

public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule022
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
