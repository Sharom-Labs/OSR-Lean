module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.conditions rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.body rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.result rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.conditions rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.body
        rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.result rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.conditions rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.body rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.result rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, ⟨H9, H10⟩, hp3.1⟩, ⟨hp8.1, H8⟩, ⟨H9, H10⟩, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩,
      ⟨H9, H10⟩, hp3.1⟩, hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
