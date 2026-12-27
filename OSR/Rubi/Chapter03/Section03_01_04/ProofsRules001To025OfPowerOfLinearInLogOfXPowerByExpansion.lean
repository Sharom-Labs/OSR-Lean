module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter03.Section03_01_04.Lemmas.Provenance -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule005OfXPowerAndBinomialPowerAndPowerOfLinearInLogOfXPowerBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule019OfXPowerAndQuadraticBinomialPowerAndLinearInLogOfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule023OfLinearPowerAndPowerOfLinearInLogOfXPowerAndXByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule025OfBinomialPowerAndPowerOfLinearInLogOfXPowerAndXByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules001To003OfPowerOfLinearInLogOfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules008To012OfPowersOfLinearInLogOfXPowerOrBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules015To017OfXPowerAndLinearPowerAndPowerOfLinearInLogOfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules028To077OfBinomialPowersAndLogOfXPower -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn1 : d * x + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show d + e * x⁻¹ = (d * x + e) * (1 / x) by field_simp, h, zero_mul])
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x⁻¹) (e := (k1 : 𝕜)) (r := (d * x + e) ^ k1 * (x ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show d + e * x⁻¹ = (d * x + e) * x ^ (-1 : ℤ) by
          field_simp, mul_zpow, ← zpow_mul x, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : e + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := e + d * x) (e := (k1 : 𝕜)) (r := (d * x + e) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show e + d * x = (d * x + e) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, ⟨H4, H5⟩, H6⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow x n = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (d * x + e) ^ k1 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize P.pow (a + b * X4) p = X5 at *
  field_simp

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_real : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.HoldsForAllExponents .real :=
    rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_complex : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.conditions rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.result rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p,
      env "d" = d, env "e" = e, env "r" = r at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + k3) = x ^ k2 * x ^ k3 := zpow_eq_of_two_exponent_shift (m := k2) (n := k3)
      (L.pow.ne_zero _ _ H6) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜) + (k2 : 𝕜)) (r := x ^ k2 * x ^ k3) (k2 + k3)
      ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2] at H11 ⊢
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp4.2]
  refine ⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp4.1⟩, ⟨hp3.1, ⟨H7, H8⟩, hp4.1⟩, hp2.1, H11⟩, ⟨H4, H4⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize x ^ k3 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize (a + b * I.ln (c * X1)) ^ k1 = X5 at *
  generalize eD1 : d + e * X3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_complex : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.conditions rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.body
        rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.result rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + e * x)
      ((k2 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp2.2]
  refine ⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, H6, ⟨H7, H8⟩, hp2.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X4 at *
  field_simp
  ring

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.conditions
        rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.result
        rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + e * x)
      ((k2 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp2.2]
  refine ⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, H6, ⟨H7, H8⟩, hp2.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X4 at *
  field_simp
  ring

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_complex : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.conditions rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.body
        rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.result rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k2 : 𝕜)) (r := (P.pow x r * e + d) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (P.pow x r * e + d) ^ (k2 + 1) = (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d) :=
      zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k2 : 𝕜) + 1) (r :=
      (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H7, hp4.1⟩, ⟨H9, H10⟩, hp3.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨hp1.1, H7, hp2.1⟩, ⟨H9,
      H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X5 at *
  field_simp
  ring

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.conditions
        rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.result
        rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k2 : 𝕜)) (r := (P.pow x r * e + d) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln
      (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (P.pow x r * e + d) ^ (k2 + 1) = (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d) :=
      zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k2 : 𝕜) + 1) (r :=
      (P.pow x r * e + d) ^ k2 * (P.pow x r * e + d)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H7, hp4.1⟩, ⟨H9, H10⟩, hp3.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨hp1.1, H7, hp2.1⟩, ⟨H9,
      H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X5 at *
  field_simp
  ring

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_complex : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.x rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.conditions rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.body rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.result rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals
        rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hr := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hr
  refine ⟨fun _ => ((env "n"))⁻¹, fun v => P.pow v (env "n"), fun v hF => ?_⟩
  simp only [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  obtain ⟨h0, j, hr⟩ := hr
  obtain ⟨⟨k₂, k₃⟩, k₁, -, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₂
  have hN := L.alg.ne_zero _ _ k₂
  have hd : HasStrictDerivAt (fun w => P.pow w (env "n")) ((env "n") * P.pow v
      (env "n") * v⁻¹) v := by
    simpa using hasStrictDerivAt_mul_pow L.pow k₂ 1
  have hrn : (env "r") = (env "n") * j := by rw [← hr]; field_simp
  have e1 : P.pow (P.pow v (env "n")) ((env "r") * ((env "n"))⁻¹) = P.pow v (env "r") := by
    rw [hr, L.pow.pow_int, hrn, (L.alg.mul_int _ _ j k₂).2]
  rw [e1]
  refine ⟨hasDerivAt_const _ _, k₂, fun E hE _ => ⟨by rw [hE "n" (by decide) (by decide)]; exact h0,
    hE "n" (by decide) (by decide)⟩, ⟨k₃, ⟨h0, by rw [hr]; exact L.pow.int_defined _ _ hN⟩, hN,
        k₄⟩, _,
    hd, mul_ne_zero (mul_ne_zero h0 hN) (inv_ne_zero hv), ?_⟩
  field_simp

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_real : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.HoldsForAllExponents .real := rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_complex : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
