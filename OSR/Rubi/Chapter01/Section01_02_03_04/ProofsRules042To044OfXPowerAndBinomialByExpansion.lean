module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.conditions rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.body rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.result rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, hi1⟩, -, ⟨Hr1, -⟩, H2, H3, H4, H5, H6, H7, H8, ⟨-, Hr3⟩, -⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz2)
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)
      * 2⁻¹) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 4 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * ((x ^ k1) ^ 4 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k1) ^ 4 * c + a) = c * ((x ^ k1) ^ 4 * c + a) by ring]
    exact mul_ne_zero (H8) (hn1)
  have hn3 : (x ^ k1) ^ 2 * c - x ^ k1 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k1) ^ 2 * c + x ^ k1 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k1) ^ 2
        * L.root_sq _ Hr3 + -1 * L.root_sq _ (Hr1))
  have hn4 : I.root (a * c) 2 + -1 * I.root (2 * c * I.root (a * c) 2) 2 * x ^ k1 + c
      * (x ^ k1) ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : (x ^ k1) ^ 2 * c + x ^ k1 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k1) ^ 2 * c - x ^ k1 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k1) ^ 2
        * L.root_sq _ Hr3 + -1 * L.root_sq _ (Hr1))
  have hn6 : I.root (a * c) 2 + I.root (2 * c * I.root (a * c) 2) 2 * x ^ k1 + c
      * (x ^ k1) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -(a * c) ≠ 0 := by
    rw [show -(a * c) = (-1) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8)
  have hn8 : I.root (a * c) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (a * c) 2 * h + 1 * L.root_sq _ (Hr1))
  have hn9 : 2 * c * I.root (a * c) 2 ≠ 0 := by
    rw [show 2 * c * I.root (a * c) 2 = 2 * c * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn8)
  have hn10 : 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := by
    rw [show 2 * I.root (a * c) 2 * I.root (2 * c * I.root (a * c) 2) 2 = 2 * I.root (2 * c
        * I.root (a * c) 2) 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero Hr3 hn9))) (hn8)
  refine ⟨⟨⟨⟨H9, ⟨Hr1, Hr3⟩, Hr1,
      hp3.1⟩, ⟨⟨Hr1, ⟨Hr1, Hr3⟩,
      hp3.1⟩, hp1.1⟩, hn4⟩, ⟨H9, ⟨Hr1, Hr3⟩,
      Hr1, hp3.1⟩, ⟨⟨Hr1, ⟨Hr1,
      Hr3⟩, hp3.1⟩, hp1.1⟩, hn6⟩, ⟨⟨⟨Hr1,
      Hr1, Hr3⟩, hn10⟩, ⟨Hr1,
      Hr1, Hr3⟩, hn10⟩, ?_⟩
  have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := (L.root_ne_zero Hr3 hn9)
  have hs1 := L.root_sq _ (Hr1)
  have hd1 : c ≠ 0 := H8
  have hs2 := L.root_sq _ Hr3
  have hn11 : (2 * I.root (a * c) 2) ≠ 0 := by
    rw [show (2 * I.root (a * c) 2) = 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (hn8)
  have hd2 : (2 * I.root (a * c) 2) ≠ 0 := hn11
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (a * c) 2 = X3 at *
  generalize I.root (2 * c * X3) 2 = X4 at *
  obtain rfl : a = X3 ^ 2 / c := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H7).1
  obtain rfl : c = X4 ^ 2 / (2 * X3) := (eq_div_iff hd2).2 (by linear_combination -hs2)
  have hv_hs2 := (div_ne_zero_iff.1 H8).1
  generalize eD1 : X3 + -1 * X4 * X2 + X4 ^ 2 / (2 * X3) * X2 ^ 2 = D1 at *
  generalize eD2 : X3 + X4 * X2 + X4 ^ 2 / (2 * X3) * X2 ^ 2 = D2 at *
  generalize eD3 : X3 ^ 2 / (X4 ^ 2 / (2 * X3)) + X4 ^ 2 / (2 * X3) * X2 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_real : rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_off_all_cuts : rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_04Rule042XPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #113, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202852
  description := "RUBI 1.2.3.4 #113"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:113" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#113"

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.body rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.result rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hg2⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) = 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
  have hn3 : 2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1))
  refine ⟨⟨⟨H9, ⟨(L.rootDefined_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, H9, ⟨(L.rootDefined_of_nonneg _ Hg2), hp1.1⟩,
      hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg2), hn7⟩, (L.rootDefined_of_nonneg _ Hg2), hn7⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X3 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X3 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule043XPowerTimesBinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #114, with -a c ≥ 0. -/
def rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202853
  description := "RUBI 1.2.3.4 #114"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:114" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#114"

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * ((x ^ k1) ^ 2 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k1) ^ 2 * c + a) = c * ((x ^ k1) ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
  have hn3 : x ^ k1 * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn4 : I.root (-1 * a * c) 2 + -1 * c * x ^ k1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : x ^ k1 * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (x ^ k1 * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn6 : I.root (-1 * a * c) 2 + c * x ^ k1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, ⟨(L.rootDefined_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, H7, ⟨(L.rootDefined_of_nonneg _ Hg2), hp1.1⟩,
      hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg2), hn7⟩, (L.rootDefined_of_nonneg _ Hg2), hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * X2 = D1 at *
  generalize eD2 : X3 + c * X2 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule044XPowerTimesBinomialOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
