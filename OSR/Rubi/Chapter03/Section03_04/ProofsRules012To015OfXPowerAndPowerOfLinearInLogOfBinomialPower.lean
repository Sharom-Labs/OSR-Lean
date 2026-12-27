module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #11: rewriting as the same integral. -/
theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
