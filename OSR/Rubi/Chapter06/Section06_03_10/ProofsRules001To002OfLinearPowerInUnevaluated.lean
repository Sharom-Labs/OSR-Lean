module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_03_10.StatedRules001To002
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluated_holds_real : rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluated_holds_complex : rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluated_holds_real : rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluated_holds_complex : rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
