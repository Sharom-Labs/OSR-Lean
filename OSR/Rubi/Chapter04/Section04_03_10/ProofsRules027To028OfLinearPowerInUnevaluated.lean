module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_real : rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_complex : rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated_holds_real : rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated_holds_complex : rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
