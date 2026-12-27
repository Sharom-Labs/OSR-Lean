module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  replace H10 := H10.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H10 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H10
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H14 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨H13, Or.inr hp2.1⟩, ⟨H13, H12⟩, hn1⟩, ⟨H13, Or.inr hp2.1⟩, ⟨⟨H13, H12⟩, H13⟩, H14⟩,
      ⟨H8, H8⟩, ?_⟩
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H14 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.conditions rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.body rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.result rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, hn10⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  replace H13 := H13.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H13 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) 1 H13
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H14 ⊢
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13)))
  have hn7 := L.ne_zero_of_root_ne_zero hr1 (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13)))) (fun h => hn7 (by linear_combination h))
  refine ⟨⟨⟨H12, ⟨⟨H12, H11⟩, H12, hr1⟩, hn6⟩, ⟨H12, H12⟩, ⟨⟨H12, H11⟩, H12, Or.inr hp1.1⟩, hn8⟩, ⟨hn10, hn10⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hx2 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))
  have hx3 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(X1 * d) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(X1 * d) + X2 ^ 2) + -1 * d = D1 at *
  generalize eD2 : (-(X1 * d) + X2 ^ 2) + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.conditions rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.body rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.result rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H4 := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  refine ⟨⟨⟨H10, ⟨⟨H10, H9⟩, H10, H11⟩, H12⟩, ⟨H10, H10, H9⟩, ⟨H10, H11⟩, hn1⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (c + d * I.fn .csc (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H12 H13
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H3 hn4 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn6)) (H13)
  refine ⟨⟨⟨H11, ⟨⟨H11, H10⟩, H11, H12⟩, hn7⟩, ⟨H11, H11, H12⟩, ⟨H11, H10⟩, (L.root_ne_zero H10 hn6)⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn6)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body (rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[2]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g3 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hd : d ≠ 0 := g2
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

end OSR.Rubi
