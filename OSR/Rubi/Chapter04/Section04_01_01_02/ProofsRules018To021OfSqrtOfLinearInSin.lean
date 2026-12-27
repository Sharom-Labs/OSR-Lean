module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.conditions rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.body rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.result rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.cos (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (g * I.cos
      (e + f * x)) 2 * (g * I.cos (e + f * x))) 1 H5
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨H6, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨⟨⟨⟨hr1, H6⟩, mul_ne_zero (H4) (H2)⟩,
      mul_ne_zero (by norm_num) (H3)⟩, fun _ => (L.pow.ne_zero _ _ H5), fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(g * I.root (g * I.cos (e + f * x)) 2 * (2 * a + 2 * b * I.sin
      (e + f * x) - I.root (a + b * I.sin (e + f * x)) 2 ^ 2))) / (2 * I.cos (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((g * (2 * a * b * I.sin (e + f * x) ^ 2 - 2 * a * b - a * I.sin
      (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ^ 2 + 2 * b ^ 2 * I.sin
      (e + f * x) ^ 3 - 2 * b ^ 2 * I.sin (e + f * x) - 2 * b * I.sin (e + f * x) ^ 2 * I.root
      (a + b * I.sin (e + f * x)) 2 ^ 2 + b * I.root (a + b * I.sin (e + f * x)) 2 ^ 2)) /
      (2 * b * I.cos (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.cos
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)))) hs1 ?_
  have hs2 := L.root_sq _ H6
  refine eq_of_eq_add_mul_sub ((-(g ^ 2 * (a ^ 2 * I.sin (e + f * x) + 2 * a * b * I.sin
      (e + f * x) ^ 2 - 2 * a * b - b ^ 2 * I.sin (e + f * x)))) / (2 * a * b * I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (g * I.cos (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)))) hs2 ?_
  refine eq_of_eq_add_mul_sub ((-(g ^ 2 * I.sin (e + f * x))) / (2 * a * b * I.root (a + b * I.sin
      (e + f * x)) 2 * I.root (g * I.cos (e + f * x)) 2)) hq1 ?_
  have hn3 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination g * h)
  have hx1 : I.root (g * I.cos (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize I.root (g * X2) 2 = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule019CosToThreeHalvesOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.conditions rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.body rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.result rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹ + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2) 0 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : f * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
      (a + b * I.sin (e + f * x))) ≠ 0 := by
    rw [show f * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * (I.root (a + b * I.sin (e + f * x)) 2 *
        (a + b * I.sin (e + f * x))) = ((k1 : 𝕜) - 1) * f * g * I.root (a + b * I.sin
        (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (H1)) (H7)) (hn1)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨H5, Or.inr hp2.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨hp1.1, Or.inr hp2.1, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((3 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2) /
      (((k1 : 𝕜) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (((-1) * 3 * P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) /
      (((k1 : 𝕜) - 1) * I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) ^ 2)) hq1 ?_
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule020CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.conditions rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.body rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.result rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow (g * I.cos
      (e + f * x)) ((k1 : 𝕜) / 2) * (g * I.cos (e + f * x)) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * f * g * ((k1 : 𝕜) / 2 + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show a * f * g * ((k1 : 𝕜) / 2 + 1) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * a * f * g * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H2))
        (H1)) (H7)) (hn2)
  have hn4 : 2 * g ^ 2 * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * g ^ 2 * ((k1 : 𝕜) / 2 + 1) = ((k1 : 𝕜) + 2) * g ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (hn2) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, Or.inr hp4.1, mul_ne_zero (H7) (hn1)⟩, ⟨⟨⟨hp1.1, H6, hn3⟩, hn4⟩, fun _ => hn1⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (a ^ 2 *
      (k1 : 𝕜) + a ^ 2 + b ^ 2)) / (a * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) ((k1 : 𝕜) / 2) * (I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + I.sin (e + f * x) ^ 2 + 1))) / (a * I.root (a + b * I.sin (e + f * x)) 2 *
      ((k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.root (a + b * X1) 2 = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule021CosPowerOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
