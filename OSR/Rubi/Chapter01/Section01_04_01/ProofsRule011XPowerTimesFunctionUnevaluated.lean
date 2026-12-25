module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRule011
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_04_01Rule011XPowerTimesFunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule011XPowerTimesFunctionUnevaluated.heads rubi01_04_01Rule011XPowerTimesFunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule011XPowerTimesFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_04_01Rule011XPowerTimesFunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule011XPowerTimesFunctionUnevaluated.heads rubi01_04_01Rule011XPowerTimesFunctionUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule011XPowerTimesFunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
