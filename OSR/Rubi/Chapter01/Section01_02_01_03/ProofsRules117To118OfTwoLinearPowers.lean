module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.WeightedRecurrence

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.body
      rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t source
  simpa [rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using source

theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.body
      rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t source
  simpa [rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated, Defined, eval, assignmentWithIntegralValues] using source

theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real_integer_exponents : rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.Holds .real :=
  rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex_integer_exponents : rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated.Holds .complex :=
  rubi01_02_01_03Rule117TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws_integer_exponents FieldInterpretation.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_03Rule118TwoLinearPowersTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_03Rule118TwoLinearPowersTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_03Rule118TwoLinearPowersTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_03Rule118TwoLinearPowersTimesPowerOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi
