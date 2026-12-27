module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rewriting powers of cosine using the sine-square identity -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written sine-square rewrite without order selection tests. -/
def rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder : CalculusRule := { rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder"
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.conditions rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.body rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.result rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder, rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : p = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x) ^ 2) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := (I.cos
      (e + f * x) ^ k1) ^ 2) k1 (pow_ne_zero _ ((L.pow.ne_zero _ _ H9)))
      (by ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp3.2, and_true]
  refine ⟨⟨⟨H10, H11⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder_holds_real : rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.HoldsForAllExponents .real := rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder_holds_complex : rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule066CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws InterpretationLaws.complex

/-- The written sine-square rewrite without order selection tests. -/
def rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder : CalculusRule := { rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder"
  conditions := [.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.conditions rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.body rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.result rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder, rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨k1, hi1⟩ := hc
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
      (by ring) (by
      rw [show I.cos (e + f * x) ^ 2 = I.cos (e + f * x) ^ (2 : ℤ) by
          exact (zpow_ofNat _ 2).symm, ← zpow_mul (I.cos (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H11, H12⟩, hp2.1⟩, ?_⟩
  ring

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder_holds_real : rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.HoldsForAllExponents .real := rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder_holds_complex : rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule093CosPowerTimesTwoPowersOfLinearInSinRewritingWithEvenCosineOrder_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
