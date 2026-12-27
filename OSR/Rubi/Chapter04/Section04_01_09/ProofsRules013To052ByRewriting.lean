module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules005To052
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated.heads rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated.heads rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule051LinearInSinTimesPowerOfQuadraticInSinUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated.heads rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated.heads rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule052LinearInCosTimesPowerOfQuadraticInCosUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨H8, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.heads], fun E _ => rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.heads rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting.heads], fun E _ => rubi04_01_09Rule013SinPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨H8, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.heads], fun E _ => rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.heads rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting.heads], fun E _ => rubi04_01_09Rule014CosPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hz2 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H8)))
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H11 ⊢
  have hn1 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  exact ⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩

theorem rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule023CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hz2 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H8)))
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H11 ⊢
  have hn1 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  exact ⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩

theorem rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real := rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule024SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (d + e * x) ^ (-(2 * k1)) = ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.tan_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.sin (d + e * x) ^ k1) ^ 2 * ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * I.cos (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hz4 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.fn.tan_ne _ H8)))
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn1 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.tan_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule033TanPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.fn.cot_ne _ H8)))
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn1 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real := rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule034CotPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.sin (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.sin (d + e * x) ≠ 0 := (L.fn.cot_ne _ H8)
  have hn1 : I.cos (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * (1 / I.sin
        (d + e * x)) by
        (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.sin (d + e * x) ^ (-(2 * k1)) = ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.cot_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) * (I.sin (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.cos (d + e * x) ^ k1) ^ 2 * ((I.sin (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) * (I.sin (d + e * x))⁻¹ = I.cos (d + e * x) * I.sin (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.cos (d + e * x) = X2 at *; generalize I.sin
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := (k2 : 𝕜)) (r := I.sin (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.sin (d + e * x) ^ (2 * k2) = (I.sin (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hn2 : I.cos (d + e * x) ^ 2 ≠ 0 := by
    rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) k1 (hn2)
      (by push_cast; ring) (by
      rw [show I.cos (d + e * x) ^ 2 = I.cos (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.cot_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.cot_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn3 : (I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.sin (d + e * x) ^ k2) ^ 2 * c + I.sin
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.sin (d + e * x) ^ k2 + c * (I.sin (d + e * x) ^ k2) ^ 2 = ((I.sin
          (d + e * x) ^ k2) ^ 2 * c + I.sin (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.cot_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule043CotPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  have key0 : 1 + -1 * I.cos (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 := by
    linear_combination -L.fn.sq (d + e * x)
  simp only [key0] at hF ⊢
  obtain ⟨rfl, ⟨k1, hi1⟩, H1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hx1 : I.cos (d + e * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn1 : I.sin (d + e * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * (1 / I.cos
        (d + e * x)) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (d + e * x) ^ (2 * k1) = (I.sin (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (d + e * x) ^ (-(2 * k1)) = ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.fn.tan_ne _ H8) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) * (I.cos (d + e * x))⁻¹) (e := 2 * (k1 : 𝕜)) (r :=
      (I.sin (d + e * x) ^ k1) ^ 2 * ((I.cos (d + e * x) ^ k1) ^ 2)⁻¹) (2 * k1)
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) * (I.cos (d + e * x))⁻¹ = I.sin (d + e * x) * I.cos (d + e * x) ^
          (-1 : ℤ) by
          (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
            (d + e * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (d + e * x)),
            show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := (k2 : 𝕜)) (r := I.cos (d + e * x) ^ k2) k2
      (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz3 : I.cos (d + e * x) ^ (2 * k2) = (I.cos (d + e * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k2 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k2) ^ 2) (2 * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz3)
  have hn2 : I.sin (d + e * x) ^ 2 ≠ 0 := by
    rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.sin
      (d + e * x) ^ k1) ^ 2) k1 (hn2)
      (by push_cast; ring) (by
      rw [show I.sin (d + e * x) ^ 2 = I.sin (d + e * x) ^ (2 : ℤ) by
          first | ring1 | exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.sin (d + e * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hz4 : I.cos (d + e * x) ^ (2 * k1) = (I.cos (d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H8) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.cos (d + e * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (d + e * x) ^ k1) ^ 2) (2 * k1) ((L.fn.tan_ne _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H12 ⊢
  have hn3 : (I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a ≠ 0 := fun h =>
      (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2)
      (e := (k3 : 𝕜)) (r := ((I.cos (d + e * x) ^ k2) ^ 2 * c + I.cos
      (d + e * x) ^ k2 * b + a) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * I.cos (d + e * x) ^ k2 + c * (I.cos (d + e * x) ^ k2) ^ 2 = ((I.cos
          (d + e * x) ^ k2) ^ 2 * c + I.cos (d + e * x) ^ k2 * b + a) by ring, ])
  simp only [hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, ⟨hp2.1, hp3.1⟩, hp6.1⟩, hp5.1, pow_ne_zero _ ((zpow_ne_zero k1
      (L.fn.tan_ne _ H8)))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real := rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_09Rule044TanPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
