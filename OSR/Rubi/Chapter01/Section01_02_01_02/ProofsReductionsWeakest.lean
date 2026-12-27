module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination e * h)
  have hn2 : b + c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := x ^ k1 * (b + c * x) ^ k1) k1 (L.pow.ne_zero _ _ H2)
      (by push_cast; ring) (by
      rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring, mul_zpow])
  have hn3 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn3)
      (by push_cast; ring) (rfl)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1 * x ^ k1)) 1 k1 H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn5 : b + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := b + c * x) (e := (k1 : 𝕜)) (r := (b + c * x) ^ k1) k1 (hn5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨hp2.1, (zpow_ne_zero k1 hn3)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn3)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (b + c * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  field_simp

theorem rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.body rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.result rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  exact hF

theorem rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule006LinearTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.body rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.result rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule056LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.body rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.result rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule071LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.conditions rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.body rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.result rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_real : rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_complex : rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.conditions rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.body rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.result rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  refine ⟨⟨H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting_holds_real : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting_holds_complex : rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨hp1.1, ⟨⟨hn2, hp1.1⟩, hn2⟩, ?_⟩
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.conditions rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.body rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.result rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m - 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : c * (m + -1 * 1) ≠ 0 := by
    rw [show c * (m + -1 * 1) = (m - 1) * c by ring]
    exact mul_ne_zero (hn1) (H1)
  refine ⟨⟨hp3.1, H4⟩, ⟨⟨hp1.1, hn2⟩, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + -1 * 1 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_real : rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_complex : rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.conditions rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.body rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.result rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_real : rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_complex : rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.result rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule070LinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.conditions rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.body rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.result rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m - 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : c * (m + -1 * 1) ≠ 0 := by
    rw [show c * (m + -1 * 1) = (m - 1) * c by ring]
    exact mul_ne_zero (hn1) (H1)
  refine ⟨⟨hp3.1, H4⟩, ⟨⟨hp1.1, hn2⟩, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn3 : m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + -1 * 1 = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_real : rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_complex : rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.conditions rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.body rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.result rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  refine ⟨⟨H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting_holds_real : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting_holds_complex : rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.conditions rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.body rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.result rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  refine ⟨⟨hF, hF⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_real : rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_complex : rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
