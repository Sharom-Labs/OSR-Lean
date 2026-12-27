module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules013To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated.heads rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated.heads rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule015ArctanOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated.heads rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated.heads rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule016ArccotOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
