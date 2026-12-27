module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Recurrences for affine sine powers without order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence with only its formula conditions. -/
def rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H5, hn3⟩ := hc
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 := mul_ne_zero H5 hn3
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * b * d * (2 * m))) /
      (((2 * m) + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule020PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
