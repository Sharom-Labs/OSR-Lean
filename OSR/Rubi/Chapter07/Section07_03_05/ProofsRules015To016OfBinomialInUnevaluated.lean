module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules015To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated.heads rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated.heads rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule015ArctanhOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated.heads rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated.heads rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule016ArccothOfLinearOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
