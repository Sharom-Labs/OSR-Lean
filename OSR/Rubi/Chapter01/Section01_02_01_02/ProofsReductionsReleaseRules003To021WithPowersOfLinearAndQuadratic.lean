module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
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

theorem rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H1 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1) * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hn2 : c ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = c * (2 * d / e) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = d * (2 * c / e) by (field_simp <;> ring), h, zero_mul])
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule014LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.body rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.result rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule011LinearPowerTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.body rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.result rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  refine ⟨hF, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule003LinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.conditions rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.body rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.result rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H1 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : c ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = c * (2 * d / e) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d + e * x ≠ 0 := fun h => hF (by
    rw [show (d + e * x) * (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) = (d + e * x) * ((a * e + 2 * c * d * x + c * e * x ^ 2) / e) by (field_simp <;> ring), h, zero_mul])
  have hn4 : (-1) * 2 * c * d / -e + 2 * c * x ≠ 0 := by
    rw [show (-1) * 2 * c * d / -e + 2 * c * x = (2 * c * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (H1)
  have hn5 : a * e + 2 * c * d * x + c * e * x ^ 2 ≠ 0 := fun h => hF (by
    rw [show (d + e * x) * (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) = (a * e + 2 * c * d * x + c * e * x ^ 2) * ((d + e * x) / e) by (field_simp <;> ring), h, zero_mul])
  have hn6 : a + (-1) * 2 * c * d / -e * x + c * x ^ 2 ≠ 0 := by
    rw [show a + (-1) * 2 * c * d / -e * x + c * x ^ 2 = ((a * e + 2 * c * d * x + c * e * x ^ 2)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (hn5) (H1)
  have hn7 : d ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = d * (2 * c / e) by (field_simp <;> ring), h, zero_mul])
  have hn8 : a * e ^ 2 - c * d ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn9 : d * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show d * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) = ((-4) * c * d * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn7)) (hn8)) (pow_ne_zero _ H1)
  have hn10 : d ^ 2 * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show d ^ 2 * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) = ((-4) * c * d ^ 2 * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ hn7)) (hn8)) (pow_ne_zero _ H1)
  refine ⟨⟨hn4, hn6⟩, ⟨hn9, hn10⟩, ?_⟩
  have hn11 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c ≠ 0 := by
    rw [show ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = ((-4) * c * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn8)) (pow_ne_zero _ H1)
  have hn12 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize eD1 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = D1 at *
  generalize eD2 : (-1) * 2 * c * d / -e + 2 * c * x = D2 at *
  generalize eD3 : a + (-1) * 2 * c * d / -e * x + c * x ^ 2 = D3 at *
  generalize eD4 : d + e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion_holds_real : rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion_holds_complex : rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule009OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H1 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1) * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : c ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = c * (2 * d / e) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d ≠ 0 := fun h => H2 (by
    rw [show (-1) * 2 * c * d / -e = d * (2 * c / e) by (field_simp <;> ring), h, zero_mul])
  have hn4 : a * e ^ 2 - c * d ^ 2 ≠ 0 := fun h => H4 (by linear_combination h)
  have hn5 : d ^ 2 * (m + 1) * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show d ^ 2 * (m + 1) * (((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c) = ((-4) * (m + 1) * c * d ^ 2 * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (pow_ne_zero _ hn3)) (hn4)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn5⟩, ?_⟩
  have hn6 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c ≠ 0 := by
    rw [show ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = ((-4) * c * (a * e ^ 2 - c * d ^ 2)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn4)) (pow_ne_zero _ H1)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : ((-1) * 2 * c * d / -e) ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
