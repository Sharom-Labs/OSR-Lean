module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.1.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.conditions rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.body rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.result rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) - 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * g * ((k1 : 𝕜) / 2 + -1 * 1) * (a + b * I.sin (e + f * x)) ≠ 0 := by
    rw [show a * f * g * ((k1 : 𝕜) / 2 + -1 * 1) * (a + b * I.sin (e + f * x)) = (1 / 2) * ((k1 : 𝕜) - 2) * a * f * g * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H2)) (H1)) (H7)
  have hn3 : a * ((k1 : 𝕜) / 2 + -1 * 1) ≠ 0 := by
    rw [show a * ((k1 : 𝕜) / 2 + -1 * 1) = (1 / 2) * ((k1 : 𝕜) - 2) * a by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)
  refine ⟨H6, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2) / (((k1 : 𝕜) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) / (((k1 : 𝕜) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hn4 : (k1 : 𝕜) / 2 + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + -1 * 1 = (1 / 2) * ((k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (g * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize eD1 : (k1 : 𝕜) / 2 + -1 * 1 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction_holds_real : rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction_holds_complex : rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
