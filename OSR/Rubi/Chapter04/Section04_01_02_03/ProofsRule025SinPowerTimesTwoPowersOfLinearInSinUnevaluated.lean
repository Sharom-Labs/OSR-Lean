module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRule025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated.heads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated.heads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
