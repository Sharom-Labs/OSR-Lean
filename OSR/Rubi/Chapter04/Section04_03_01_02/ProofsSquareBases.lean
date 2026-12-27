module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutSubstitution
import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsOffCutSubstitution

@[expose] public section

/-! # Rubi section 4.3.1.2: factors with a power of a square, over ℝ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts.heads rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts.heads], fun E _ => rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := InterpretationLaws.realWithHeads E
      have hF := hN.self_of_nhds
      slope_values [rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.2))))⟩

end OSR.Rubi
