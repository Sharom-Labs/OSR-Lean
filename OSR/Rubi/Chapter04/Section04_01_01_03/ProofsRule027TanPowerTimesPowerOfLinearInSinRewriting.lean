module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules027To028OfTanPowerAndPowerOfLinearInSin -- shake: keep (proof discovery)

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.1.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.result
      rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨-, ⟨j, rfl⟩, k, hk⟩ := hc
  obtain rfl : p = 2 * k := by linear_combination 2 * hk
  obtain ⟨⟨ht, hp⟩, hm⟩ := hF
  have h0 := L.pow.ne_zero _ _ hp
  have hc0 := L.fn.tan_ne _ ht
  rw [L.fn.tan_eq] at h0
  have hs0 : I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul h0
  have h1 : 1 - I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  have h2 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  simp only [h1, h2, L.powDefined_two_mul_int_iff_ne_zero, L.pow_int_defined_iff_ne_zero, L.pow_two_mul_int, L.pow_int, L.fn.tan_eq,
    mul_zpow, inv_zpow] at hm ⊢
  refine ⟨⟨⟨hs0, hm⟩, pow_ne_zero 2 hc0, zpow_ne_zero _ (pow_ne_zero 2 hc0)⟩, ?_⟩
  rw [pow_two (I.cos _), mul_zpow]
  ring

theorem rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule027TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
