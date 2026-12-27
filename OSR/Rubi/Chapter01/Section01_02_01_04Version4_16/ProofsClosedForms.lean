module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: results without an integral -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.conditions rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.body rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.result rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2) 1 (2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 (1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + 2 + -1) (r := P.pow x m * x) 1 (1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 (0) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero H2 H1⟩, ?_⟩
  generalize P.pow x m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  field_simp
  first
    | linear_combination (X1 * X2 * x) * hq1
    | linear_combination (-(X1 * X2 * x)) * hq1
    | linear_combination hq1
    | linear_combination -hq1

theorem rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_real : rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
