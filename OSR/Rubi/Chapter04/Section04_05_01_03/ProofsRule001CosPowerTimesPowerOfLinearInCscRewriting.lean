module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedRules001To007
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_01_03.ProofsRules001To007OfPowerOfLinearInCscAndCosPower -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.result
      rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨⟨k, rfl⟩, hm⟩ := hc
  obtain rfl := hm
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨C0, h1, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h1
  have h2 : a + b * (I.sin (e + f * x))⁻¹ =
      (b + a * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    field_simp
    ring
  rw [h2] at hu ⊢
  simp only [mul_zpow, inv_zpow]
  exact ⟨⟨⟨L.fn.cot_of _ S0, mul_ne_zero C0 (inv_ne_zero S0)⟩, left_ne_zero_of_mul hu⟩, by ring⟩

theorem rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting_holds_real : rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
