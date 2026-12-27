module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.2.1: reduction formulas with powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, n1, f0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (a + b * I.sin (e + f * x)) (m + -1 * 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + -1 * 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))⁻¹ := by
    have := L.pow_shift_int H1 (-1) (q := m + -1 * 1) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (a + b * I.sin (e + f * x)) (m + -1 * 1 + -1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + -1 * 1 + -1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) ^ (-2 : ℤ) := by
    have := L.pow_shift_int H1 (-2) (q := m + -1 * 1 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (c + d * I.sin (e + f * x)) (n + -1) ∧ P.pow (c + d * I.sin (e + f * x)) (n + -1) = P.pow (c + d * I.sin (e + f * x)) (n) * (c + d * I.sin (e + f * x))⁻¹ := by
    have := L.pow_shift_int H2 (-1) (q := n + -1) (by push_cast; ring)
    simpa using this
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [s0.1, s0.2, s1.1, s1.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (a + b * I.sin (e + f * x)) m = X
  generalize P.pow (c + d * I.sin (e + f * x)) n = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
