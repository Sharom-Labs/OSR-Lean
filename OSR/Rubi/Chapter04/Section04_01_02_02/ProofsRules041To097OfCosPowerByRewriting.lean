module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated.heads rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated.heads rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.conditions rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.body rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.result rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := I.sin (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, hp1.1, H10⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.heads rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.heads rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H10, H11, hp1.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.heads rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.heads rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, H9, hp1.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule041CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H8, H9, hp1.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule052CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, -, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, and_true]
  refine ⟨⟨H9, hp1.1, H11⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule089CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (hn1)
      (by push_cast; ring) (hz1)
  have hz2 : g ^ (-k1) = (g ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * (I.cos (e + f * x))⁻¹) ^ (-k1) = (g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1 := by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz2]
  have hp2 := L.shift (v := g * (I.cos (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc1 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerHasValue.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (g * I.cos (e + f * x)) (p + -1 * (k1 : 𝕜)) ((P.pow (g * (I.cos
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) := (Mo.mul (Mo.inv hp2) hc1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H1); have hz1 : g ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * (k1 : 𝕜)) (r := (P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * (k1 : 𝕜) + -1) (r := (P.pow (g *
      (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g * I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : g ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.cos (e + f * x) ^ (k1 + 1) = I.cos (e + f * x) ^ k1 * I.cos (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.sec_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (g * (I.cos (e + f * x))⁻¹) ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ * (I.cos
      (e + f * x) ^ k1 * I.cos (e + f * x)) := by
    rw [show g * (I.cos (e + f * x))⁻¹ = g * I.cos (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4]
  have hp5 := L.shift (v := g * (I.cos (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (g * (I.cos (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * g⁻¹ * (I.cos (e + f * x) ^ k1 * I.cos
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (g * I.cos (e + f * x)) ^ k1 = I.cos (e + f * x) ^ k1 * g ^ k1 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow]
  have hp6 := L.shift (v := g * I.cos (e + f * x)) (e := p) (r := (P.pow (g * (I.cos
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.cos (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (I.cos (e + f * x) ^ k1 * g ^ k1)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, hp6.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.sec_ne _ H1))))))
      ((L.pow_ne hc1.1))) (mul_ne_zero ((zpow_ne_zero k1 (L.fn.sec_ne _ H1)))
      ((zpow_ne_zero k1 hn1)))⟩, ⟨⟨⟨hp1.1, hp3.1⟩, H1, hp2.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerHasValue.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) (P.pow (g ^ 2) (p + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := g ^ 2) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (g * (I.cos (e + f * x))⁻¹) p ≠ 0 := (L.pow_ne H2)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H1))
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1⁻¹) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize P.pow (c + d * X2) n = X5 at *
  generalize g ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) = X8 at *
  field_simp
  ring

theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.conditions rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.body rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.result rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (hn1)
      (by push_cast; ring) (hz1)
  have hz2 : g ^ (-k1) = (g ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * (I.sin (e + f * x))⁻¹) ^ (-k1) = (g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz2]
  have hp2 := L.shift (v := g * (I.sin (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc1 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerHasValue.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (g * I.sin (e + f * x)) (p + -1 * (k1 : 𝕜)) ((P.pow (g * (I.sin
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) := (Mo.mul (Mo.inv hp2) hc1).congr (by
      have hz0 : g ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := g * I.sin (e + f * x)) (e := p + -1 * (k1 : 𝕜)) (r := (P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * I.sin (e + f * x)) (e := p + -1 * (k1 : 𝕜) + -1) (r := (P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : g ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (g * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (g ^ k1)⁻¹ * g⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4]
  have hp5 := L.shift (v := g * (I.sin (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (g * (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * g⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : (g * I.sin (e + f * x)) ^ k1 = g ^ k1 * I.sin (e + f * x) ^ k1 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring, mul_zpow]
  have hp6 := L.shift (v := g * I.sin (e + f * x)) (e := p) (r := (P.pow (g * (I.sin
      (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜)) * (g ^ k1 * I.sin (e + f * x) ^ k1)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, hp6.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))))))
      ((L.pow_ne hc1.1))) (mul_ne_zero ((zpow_ne_zero k1 hn1)) ((zpow_ne_zero k1
      (L.fn.csc_ne _ H1))))⟩, ⟨⟨⟨hp1.1, hp3.1⟩, H1, hp2.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩,
      fun ψ => ?_⟩
  have hc2 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) _ := (PowerHasValue.of (Mo.sq (p + -1 * (k1 : 𝕜))
      (u := g) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (g ^ 2) (p + -1 * (k1 : 𝕜)) (P.pow (g ^ 2) (p + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := g ^ 2) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g ^ 2) (p + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (g * (I.sin (e + f * x))⁻¹) p ≠ 0 := (L.pow_ne H2)
  have hx4 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X1⁻¹) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize P.pow (c + d * X2) n = X5 at *
  generalize g ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (g ^ 2) (p + -1 * (k1 : 𝕜)) = X8 at *
  field_simp
  ring

theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.heads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.heads], fun E _ => rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "m" = m at *
  have key0 : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨H1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, ⟨k3, hi2⟩, -, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = 2 * (k3 : 𝕜) := by linear_combination 2 * hi2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k3) = (I.cos (e + f * x) ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k3 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k3) ^ 2) (2 * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x) ^ 2) (e := 2 * (k3 : 𝕜) * 2⁻¹) (r := (I.cos
      (e + f * x) ^ k3) ^ 2) k3 (pow_ne_zero _ ((L.pow.ne_zero _ _ H9)))
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k3 = 2 * k3 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m,
      env "c" = c, env "d" = d, env "n" = n at *
  have key0 : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by
    linear_combination -L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨H1, ⟨k1, hi1⟩, Hg1, -, -, Ho1, Ho2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H10)))
      (by push_cast; ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H11, H12⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
