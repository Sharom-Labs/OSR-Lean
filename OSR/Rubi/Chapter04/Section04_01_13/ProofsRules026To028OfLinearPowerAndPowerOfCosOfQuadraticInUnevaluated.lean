module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_13Rule026LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule026LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule026LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule026LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
