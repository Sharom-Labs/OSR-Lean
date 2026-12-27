module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules001To003OfCscPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules004To007WithPowersOfCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules008To011WithPowersOfLinearInCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules012To016OfPowersOfLinearInCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules017To018WithPowersOfLinearInCscByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules020To021OfPowerOfLinearInCsc -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.conditions rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.body rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.result
      rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have r0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain rfl : b = 0 := by simpa using (by tauto : (0 : 𝕜) ^ 2 - b ^ 2 = 0)
    exact absurd (by tauto) (by simpa [r0] using hF)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (c + d * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule008SquareOfLinearInCscReduction.conditions rubi04_05_01_01Rule008SquareOfLinearInCscReduction.body rubi04_05_01_01Rule008SquareOfLinearInCscReduction.result
      rubi04_05_01_01Rule008SquareOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_01Rule008SquareOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  exact ⟨⟨hF, hF⟩, by ring⟩

theorem rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule008SquareOfLinearInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule008SquareOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
