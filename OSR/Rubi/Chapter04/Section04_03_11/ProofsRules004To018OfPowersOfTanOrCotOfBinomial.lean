module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.11 #13: rewriting as the same integral. -/
theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.conditions
      rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.body rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.result
      rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_real : rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #14: rewriting as the same integral. -/
theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.conditions
      rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.body rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.result
      rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_real : rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated_holds_real : rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.x rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.conditions rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.body rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.result
      rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.integrals rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution .real :=
  rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.x rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.conditions rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.body rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.result
      rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.integrals rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution .real :=
  rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.conditions rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.body
        rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.result rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_real : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.HoldsForAllExponents .real :=
    rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_complex : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.conditions rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.body rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.result rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_real : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.HoldsForAllExponents .real := rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_complex : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.conditions rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.body rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.result rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .cot (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_real : rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.HoldsForAllExponents .real := rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_complex : rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
