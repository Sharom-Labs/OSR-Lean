module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules015To017
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated.heads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated.heads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
