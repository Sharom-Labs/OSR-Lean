module

public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedVersion4_16Rule005
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Version4_16Rule005XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
