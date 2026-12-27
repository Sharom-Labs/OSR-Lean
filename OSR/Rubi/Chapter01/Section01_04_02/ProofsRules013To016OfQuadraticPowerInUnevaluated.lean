module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules013To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_04_02Rule013QuadraticPowerUnevaluated_holds_real : rubi01_04_02Rule013QuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule013QuadraticPowerUnevaluated_holds_complex : rubi01_04_02Rule013QuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated_holds_real : rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated_holds_complex : rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule016TwoQuadraticPowersUnevaluated_holds_real : rubi01_04_02Rule016TwoQuadraticPowersUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule016TwoQuadraticPowersUnevaluated_holds_complex : rubi01_04_02Rule016TwoQuadraticPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi
