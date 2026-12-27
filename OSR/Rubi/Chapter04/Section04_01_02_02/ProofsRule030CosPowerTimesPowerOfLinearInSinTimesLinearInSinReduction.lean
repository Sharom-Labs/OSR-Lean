module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.2.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.body rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.result rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨H1, Hg1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * p + (k1 : 𝕜) + 2 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 2 0 (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0)) (fun Ho1' => O.combination _ _ _ _ 2 0 0 (by decide) Hg1 Hg1 (by push_cast; linear_combination (1) * (h0 - (2) * Ho1')))
  have hn2 : f * g * ((k1 : 𝕜) / 2 + p + 1) ≠ 0 := by
    rw [show f * g * ((k1 : 𝕜) / 2 + p + 1) = (1 / 2) * f * g * (2 * p + (k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2)) (hn1)
  have hn3 : (k1 : 𝕜) / 2 + p + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + p + 1 = (1 / 2) * (2 * p + (k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  refine ⟨⟨H8, hp4.1⟩, ⟨⟨⟨hp1.1, H9⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (g * I.cos (e + f * x)) p * b * d * (k1 : 𝕜))) / ((2 * p + (k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show 2 * p + (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + p + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (g * X1) p = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule030CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
