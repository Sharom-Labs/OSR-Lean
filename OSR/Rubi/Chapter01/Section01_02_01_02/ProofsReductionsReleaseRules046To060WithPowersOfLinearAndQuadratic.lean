module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: reductions of the release list -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.conditions rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.body rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.result rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting_holds_real : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting_holds_complex : rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.conditions rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.body rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.result rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated_holds_real : rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated_holds_complex : rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule047LinearPowerOverQuadraticUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.conditions rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.body rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.result rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_real : rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_complex : rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.conditions rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.body rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.result rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction_holds_real : rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction_holds_complex : rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1))) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + 2) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * (d + e * x) ^ 2) 1 2 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (((-1) * 2 * (p + 1)) + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-2) * (a * e ^ 2 - b * d * e + c * d ^ 2) * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : ((-1) * 2 * (p + 1)) + 1 ≠ 0 := fun h => H2 (by linear_combination -h)
  have hn4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : ((-1) * 2 * (p + 1)) + 1 = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule046LinearOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule046LinearOverQuadraticExpansion.conditions rubi01_02_01_02Rule046LinearOverQuadraticExpansion.body rubi01_02_01_02Rule046LinearOverQuadraticExpansion.result rubi01_02_01_02Rule046LinearOverQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule046LinearOverQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule046LinearOverQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_02Rule046LinearOverQuadraticExpansion_holds_real : rubi01_02_01_02Rule046LinearOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_02Rule046LinearOverQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule046LinearOverQuadraticExpansion_holds_complex : rubi01_02_01_02Rule046LinearOverQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule046LinearOverQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.conditions rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.body rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.result rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction_holds_real : rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction_holds_complex : rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
