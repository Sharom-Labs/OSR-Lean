module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRule011
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.5.2.2: reduction formulas with powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, n1, f0⟩ := hc
  obtain ⟨⟨H0, -, H1⟩, -, H2⟩ := hF
  have s0 := L.fn.csc_ne _ H0
  have ct : I.fn .cot (e + f * x) ^ 2 = I.fn .csc (e + f * x) ^ 2 - 1 := by
    rw [L.fn.cot_eq, L.fn.csc_eq]
    field_simp
    linear_combination L.fn.sq (e + f * x)
  have dc := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have ds := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have D0 : I.fnDefined .cot (e + f * x) := L.fn.cot_of _ s0
  have s0 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m + 1) ∧ P.pow (a + b * I.fn .csc (e + f * x)) (m + 1) = P.pow (a + b * I.fn .csc (e + f * x)) (m) * (a + b * I.fn .csc (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m + -1) ∧ P.pow (a + b * I.fn .csc (e + f * x)) (m + -1) = P.pow (a + b * I.fn .csc (e + f * x)) (m) * (a + b * I.fn .csc (e + f * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n + -1) ∧ P.pow (c + d * I.fn .csc (e + f * x)) (n + -1) = P.pow (c + d * I.fn .csc (e + f * x)) (n) * (c + d * I.fn .csc (e + f * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (a + b * I.fn .csc (e + f * x)) m = X
  generalize P.pow (c + d * I.fn .csc (e + f * x)) n = Y
  simp only [H0, D0, dc, ds, implies_true, true_and, and_true]
  generalize I.fn .csc (e + f * x) = S at *
  generalize I.fn .cot (e + f * x) = C at *
  have a00 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -h2)
    exact a0 (by rw [b0]; ring)
  refine ⟨by simp only [ne_eq, mul_eq_zero, not_or]; tauto, ?_⟩
  obtain rfl | rfl : b = a ∨ b = -a := sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination -h2)
  · obtain rfl : c = -d := mul_left_cancel₀ a00 (by linear_combination h1)
    have s1 : 1 + S ≠ 0 := fun h => a0 (by linear_combination b * h)
    have s2 : S - 1 ≠ 0 := fun h => a1 (by linear_combination d * h)
    have d0 : d ≠ 0 := by rintro rfl; exact a1 (by ring)
    rw [show b + b * S = b * (1 + S) by ring, show -d + d * S = d * (S - 1) by ring]
    field_simp
    ring_nf
    rw [show C ^ 2 = S ^ 2 - 1 from ct]
    have n2 : 1 + m * 2 ≠ 0 := fun h => n1 (by linear_combination h)
    field_simp
    ring
  · obtain rfl : c = d := mul_left_cancel₀ a00 (by linear_combination -h1)
    have s1 : 1 - S ≠ 0 := fun h => a0 (by linear_combination a * h)
    have s2 : 1 + S ≠ 0 := fun h => a1 (by linear_combination c * h)
    have d0 : c ≠ 0 := by rintro rfl; exact a1 (by ring)
    rw [show a + -a * S = a * (1 - S) by ring, show c + c * S = c * (1 + S) by ring]
    field_simp
    ring_nf
    rw [show C ^ 2 = S ^ 2 - 1 from ct]
    have n2 : 1 + m * 2 ≠ 0 := fun h => n1 (by linear_combination h)
    field_simp
    ring

theorem rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
