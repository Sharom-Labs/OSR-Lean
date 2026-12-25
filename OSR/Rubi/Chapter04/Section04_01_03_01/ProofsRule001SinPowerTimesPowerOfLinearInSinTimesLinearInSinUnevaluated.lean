module

public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRule001
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated.heads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated.heads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
