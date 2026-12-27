module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules045To054OfXPowerAndBinomialPowerOverBinomialOrTrinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.conditions rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.body rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.result rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, Hg2, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H13 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H13⟩, ⟨⟨hp3.1,
      H7⟩, hp3.1, H7⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion_holds_real : rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion_holds_complex : rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule051XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.conditions rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.body rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.result rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, Hg2, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 H10 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1,
      H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion_holds_real : rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion_holds_complex : rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule052XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.conditions rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.body rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.result rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, Hg2, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H9 H12 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨H7, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩, ⟨H4, hp3.1,
      mul_ne_zero (H4) ((zpow_ne_zero k1 H2))⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion_holds_real : rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion_holds_complex : rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule053XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.conditions rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.body rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.result rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, Hg2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by ring) (rfl)
  have hb1 : (f * x) ^ k1 = f ^ k1 * x ^ k1 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp4 := L.shift (v := f * x) (e := m + (k1 : 𝕜)) (r := P.pow (f * x) m * (f ^ k1
      * x ^ k1)) 1 k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 H9 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨H5, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, hp2.1, H9⟩, ⟨H3, hp3.1,
      mul_ne_zero (H3) ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion_holds_real : rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion_holds_complex : rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule054XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #51, with c d^2 - b d e + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 202864
  description := "RUBI 1.2.3.4 #51"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#51"

theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.body rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.result rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H13)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H14 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + 1) (r := P.pow (d + e * x ^ k1) q * (d + e
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨hp4.1, hp1.1, H11⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ⟨⟨hp3.1, H8⟩,
      hp3.1, H8⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule055XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
