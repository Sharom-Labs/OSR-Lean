module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_03_04Version4_16.StatedVersion4_16Rule041
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated_holds_real : rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated_holds_complex : rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
