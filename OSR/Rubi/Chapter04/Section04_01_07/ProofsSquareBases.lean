module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSubstitution
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules024To025OfCosPowerAndPowerOfQuadraticBinomialInSinBySubstitution

@[expose] public section

/-! # Rubi section 4.1.7: factors with a power of a square, over ℝ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := InterpretationLaws.realWithHeads E
      have hF := hN.self_of_nhds
      slope_values [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1))))⟩

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := InterpretationLaws.realWithHeads E
      have hF := hN.self_of_nhds
      slope_values [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1))))⟩

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := InterpretationLaws.realWithHeads E
      have hF := hN.self_of_nhds
      slope_values [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.1))))⟩

end OSR.Rubi
