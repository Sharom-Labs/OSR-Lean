module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRules001To006
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_01_03.ProofsRules001To006OfSinPowerAndPowerOfLinearInTanByRewriting -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.result
      rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨hs, ht, hu⟩ := hF
  have C0 := L.fn.tan_ne _ ht
  have h1 : a + b * I.tan (e + f * x) =
      (a * I.cos (e + f * x) + b * I.sin (e + f * x)) * (I.cos (e + f * x))⁻¹ := by
    rw [L.fn.tan_eq]
    field_simp
  rw [h1] at hu ⊢
  rw [mul_zpow, inv_zpow]
  exact ⟨⟨⟨hs, left_ne_zero_of_mul hu⟩, C0, zpow_ne_zero _ C0⟩, by ring⟩

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_real : rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_complex : rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
