module

public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRules002To010
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
