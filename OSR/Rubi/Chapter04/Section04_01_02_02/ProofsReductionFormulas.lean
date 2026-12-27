module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.2.2: reduction formulas with powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, f0, k0, b0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 2) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 2) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H2 (2) (q := m + 2) (by push_cast; ring)
    simpa using this
  have t1 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have t2 : P.powDefined (a + b * I.sin (e + f * x)) (m + 2 + -1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 2 + -1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 2 + -1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule060CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, f0, k0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 2) ∧ P.pow (d * I.sin (e + f * x)) (n + 2) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have s2 : P.powDefined (d * I.sin (e + f * x)) (n + 2 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 2 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 2 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule062CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨n1, n2, n3, n4, f0, k0, b0⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have s0 : P.powDefined (d * I.sin (e + f * x)) (n + 2) ∧ P.pow (d * I.sin (e + f * x)) (n + 2) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 2) (by push_cast; ring)
    simpa using this
  have s1 : P.powDefined (d * I.sin (e + f * x)) (n + 1) ∧ P.pow (d * I.sin (e + f * x)) (n + 1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 1) (by push_cast; ring)
    simpa using this
  have s2 : P.powDefined (d * I.sin (e + f * x)) (n + 3) ∧ P.pow (d * I.sin (e + f * x)) (n + 3) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 3 := by
    have := L.pow_shift_int H1 (3) (q := n + 3) (by push_cast; ring)
    simpa using this
  have s3 : P.powDefined (d * I.sin (e + f * x)) (n + 4) ∧ P.pow (d * I.sin (e + f * x)) (n + 4) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 4 := by
    have := L.pow_shift_int H1 (4) (q := n + 4) (by push_cast; ring)
    simpa using this
  have s4 : P.powDefined (d * I.sin (e + f * x)) (n + 2 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 2 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) := by
    have := L.pow_shift_int H1 (1) (q := n + 2 + -1) (by push_cast; ring)
    simpa using this
  have s5 : P.powDefined (d * I.sin (e + f * x)) (n + 3 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 3 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 2 := by
    have := L.pow_shift_int H1 (2) (q := n + 3 + -1) (by push_cast; ring)
    simpa using this
  have s6 : P.powDefined (d * I.sin (e + f * x)) (n + 4 + -1) ∧ P.pow (d * I.sin (e + f * x)) (n + 4 + -1) = P.pow (d * I.sin (e + f * x)) (n) * (d * I.sin (e + f * x)) ^ 3 := by
    have := L.pow_shift_int H1 (3) (q := n + 4 + -1) (by push_cast; ring)
    simpa using this
  have t0 : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧ P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x)) := by
    have := L.pow_shift_int H2 (1) (q := m + 1) (by push_cast; ring)
    simpa using this
  have w0 : (n + 1 + -1 : 𝕜) = n := by ring
  have w1 : (m + 1 + -1 : 𝕜) = m := by ring
  have a0 := L.pow.ne_zero _ _ H1; have a1 := L.pow.ne_zero _ _ H2
  simp only [w0, w1, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.1, s6.2, t0.1, t0.2, H1, H2, true_and, and_true]
  generalize P.pow (d * I.sin (e + f * x)) n = X
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  have sq := L.fn.sq (e + f * x)
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  obtain ⟨d0, s0⟩ := mul_ne_zero_iff.1 a0
  refine ⟨by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or]; tauto, ?_⟩
  field_simp
  grind

theorem rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule065CosSixthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
