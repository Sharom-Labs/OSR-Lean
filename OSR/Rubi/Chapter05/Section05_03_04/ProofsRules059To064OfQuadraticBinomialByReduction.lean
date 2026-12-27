module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.conditions rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.body rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.result rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.conditions rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.body rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.result rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨⟨H7, H8⟩, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.body rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.body
        rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.conditions rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.body rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.result rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, ⟨H8, H9⟩, hp1.1⟩, ⟨⟨⟨⟨H7, ⟨H8, H9⟩, hp1.1⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
