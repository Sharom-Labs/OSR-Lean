module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "f" = f, env "p" = p at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hz1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := hz1
  have hp1 := L.shift (v := a + b * x) (e := n) (r := P.pow (a + b * x) (n + (k1 : 𝕜)) * ((a + b * x) ^ k1)⁻¹) 1 (-k1) H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := n + (k1 : 𝕜) + -1 * n) (r := (a + b * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, H2⟩, H3⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (a + b * x) (n + (k1 : 𝕜)) = X3 at *
  generalize (a + b * x) ^ k1 = X4 at *
  field_simp

theorem rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_real : rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .real := rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_complex : rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule070TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "f" = f, env "p" = p at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : m = n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hz1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a + b * x) ^ (-k1) = ((a + b * x) ^ k1)⁻¹ := hz1
  have hp1 := L.shift (v := a + b * x) (e := n) (r := P.pow (a + b * x) (n + (k1 : 𝕜)) * ((a + b * x) ^ k1)⁻¹) 1 (-k1) H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := n + (k1 : 𝕜) + -1 * n) (r := (a + b * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, H2⟩, H3⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (a + b * x) (n + (k1 : 𝕜)) = X3 at *
  generalize (a + b * x) ^ k1 = X4 at *
  field_simp

theorem rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_real : rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_complex : rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule060TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
