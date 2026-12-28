module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The cubic cosecant reduction only needs its written divisors. -/
def rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction with
    id := "integration.rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors"
    conditions := [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 2)) (.int 0)] }

theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.body rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H3, H1, hn1⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : b * f * (m + 2) ≠ 0 := by
    rw [show b * f * (m + 2) = b * f * (m + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn1)
  have hn3 : b * (m + 2) ≠ 0 := by
    rw [show b * (m + 2) = b * (m + 2) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨H6, H6, H7⟩, H6⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H6, hp1.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x) * m + 2 * b * I.fn .csc (e + f * x))) / (b * (m + 2))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  have hn4 : m + 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : m + 2 = D1 at *
  field_simp
  subst eD1
  ring


theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


end OSR.Rubi
