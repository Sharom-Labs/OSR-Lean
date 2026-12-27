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
/-- 3.4 #4: rewriting as the same integral. -/
theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
