module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.7 #20: rewriting as the same integral. -/
theorem rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.conditions
      rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.body rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.result
      rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated_holds_real : rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated_holds_complex : rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule048PowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_07Rule035PowerOfSinSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule035PowerOfSinSquaredReduction.conditions rubi04_01_07Rule035PowerOfSinSquaredReduction.body rubi04_01_07Rule035PowerOfSinSquaredReduction.result rubi04_01_07Rule035PowerOfSinSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_07Rule035PowerOfSinSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule035PowerOfSinSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + -1 * 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn3 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn4 : 2 * f * p ≠ 0 := by
    rw [show 2 * f * p = 2 * f * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn3)
  have hn5 : 2 * p ≠ 0 := by
    rw [show 2 * p = 2 * p by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  refine ⟨hp2.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hF⟩, hn4⟩, hn5⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * I.cos
      (e + f * x) * p - I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x)))) /
      (2 * p * I.sin (e + f * x))) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * I.sin (e + f * x) ^ 2) p * (2 * p - 1))) / (2 * p * I.sin
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_07Rule035PowerOfSinSquaredReduction_holds_real : rubi04_01_07Rule035PowerOfSinSquaredReduction.HoldsForAllExponents .real := rubi04_01_07Rule035PowerOfSinSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_07Rule035PowerOfSinSquaredReduction_holds_complex : rubi04_01_07Rule035PowerOfSinSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule035PowerOfSinSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_07Rule036PowerOfSinSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule036PowerOfSinSquaredReduction.conditions rubi04_01_07Rule036PowerOfSinSquaredReduction.body rubi04_01_07Rule036PowerOfSinSquaredReduction.result rubi04_01_07Rule036PowerOfSinSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_07Rule036PowerOfSinSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule036PowerOfSinSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2⟩ := hc
  have hp1 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p * (b * I.sin (e + f * x) ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.sin (e + f * x) ^ 2) (e := p + 1 + -1) (r := P.pow (b * I.sin
      (e + f * x) ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
      linear_combination (b * I.sin (e + f * x)) * h)
  have hn3 : 2 * p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : b * f * (2 * p + 1) ≠ 0 := by
    rw [show b * f * (2 * p + 1) = b * f * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn3)
  have hn5 : b * (2 * p + 1) ≠ 0 := by
    rw [show b * (2 * p + 1) = b * (2 * p + 1) by ring]
    exact mul_ne_zero (H1) (hn3)
  refine ⟨hp1.1, ⟨⟨⟨⟨(L.fn.cot_of _ hn1), hp1.1⟩, hn4⟩, hn5⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ hn1) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b * I.sin (e + f * x) ^ 2) p * I.sin (e + f * x) * (2 * I.cos
      (e + f * x) * p + I.cos (e + f * x) - I.fn .cot (e + f * x) * I.sin (e + f * x))) /
      (2 * p + 1)) (L.fn.cot_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow (b * I.sin (e + f * x) ^ 2) p) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : 2 * p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (b * X1 ^ 2) p = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_07Rule036PowerOfSinSquaredReduction_holds_real : rubi04_01_07Rule036PowerOfSinSquaredReduction.HoldsForAllExponents .real := rubi04_01_07Rule036PowerOfSinSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_07Rule036PowerOfSinSquaredReduction_holds_complex : rubi04_01_07Rule036PowerOfSinSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule036PowerOfSinSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
