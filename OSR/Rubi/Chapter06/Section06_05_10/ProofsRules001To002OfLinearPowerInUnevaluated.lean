module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_05_10.StatedRules001To002
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated_holds_real : rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated_holds_complex : rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated_holds_real : rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated_holds_complex : rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
