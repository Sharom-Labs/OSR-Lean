module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm` with a change: the condition a ≠ 0. Without it: the result divides by a, so it has no
value where that is 0, although the integrand has one. -/
def rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate : CalculusRule := {rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm with
  id := rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.id ++ "Nondegenerate"
  conditions := rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.conditions ++ [.ne (.var "a") (.int 0)]}

theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.conditions rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.body rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.result rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate, rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (a + b * x ^ 2) 2 * (a + b * x ^ 2)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H3 ⊢
  have hn1 : a * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show a * I.root (a + b * x ^ 2) 2 = a * I.root (a + b * x ^ 2) 2 by ring]
    exact mul_ne_zero (H1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2)))
  refine ⟨⟨⟨hr1, hn1⟩, fun _ => (L.pow.ne_zero _ _ H2)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_real : rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.HoldsForAllExponents .real := (rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_complex : rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_01Rule003QuadraticBinomialPowerReduction` with a change: the condition a ≠ 0; the tests on p are replaced by p ≠ -1. Without it:
the result divides by 2 a (p + 1), so it has no value where that is 0, although the integrand has
one. -/
def rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_02_01Rule003QuadraticBinomialPowerReduction with
  id := rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.body rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_01Rule003QuadraticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
