module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.HalfPower
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.conditions rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.body rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.result rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨Hr1, -⟩, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg2, -, H2, H3, H4, H5, H6, H7, H8, ⟨-, Hr3⟩, -⟩ := hc
  obtain rfl : n = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f * x) (e := (k1 : 𝕜)) (r := f ^ k1
      * x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show f * x = f * x by ring, mul_zpow])
  have hz1 : x ^ (2 * k2) = (x ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)) (r := (x ^ k2) ^ 2) (2
      * k2) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k2) = (x ^ k2) ^ 4 := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k2 : 𝕜))) (r := (x ^ k2) ^ 4) (4
      * k2) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz2)
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k2 : 𝕜)
      * 2⁻¹) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : (x ^ k2) ^ 4 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * ((x ^ k2) ^ 4 * c + a) ≠ 0 := by
    rw [show c * ((x ^ k2) ^ 4 * c + a) = c * ((x ^ k2) ^ 4 * c + a) by ring]
    exact mul_ne_zero (H8) (hn1)
  have hn3 : (x ^ k2) ^ 2 * c - x ^ k2 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k2) ^ 2 * c + x ^ k2 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k2) ^ 2
        * L.root_sq _ Hr3 + -1 * L.root_sq _ (Hr1))
  have hn4 : I.root (a * c) 2 + -1 * I.root (2 * c * I.root (a * c) 2) 2 * x ^ k2 + c
      * (x ^ k2) ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : (x ^ k2) ^ 2 * c + x ^ k2 * I.root (2 * c * I.root (a * c) 2) 2 + I.root (a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination ((x ^ k2) ^ 2 * c - x ^ k2 * I.root (2 * c * I.root (a
        * c) 2) 2 + I.root (a * c) 2) * h + (x ^ k2) ^ 2
        * L.root_sq _ Hr3 + -1 * L.root_sq _ (Hr1))
  have hn6 : I.root (a * c) 2 + I.root (2 * c * I.root (a * c) 2) 2 * x ^ k2 + c
      * (x ^ k2) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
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
  refine ⟨⟨⟨⟨hp1.1, ⟨Hr1, Hr3⟩, Hr1,
      hp4.1⟩, ⟨⟨Hr1, ⟨Hr1, Hr3⟩,
      hp4.1⟩, hp2.1⟩, hn4⟩, ⟨hp1.1, ⟨Hr1, Hr3⟩,
      Hr1, hp4.1⟩, ⟨⟨Hr1, ⟨Hr1,
      Hr3⟩, hp4.1⟩, hp2.1⟩, hn6⟩, ⟨⟨⟨Hr1,
      Hr1, Hr3⟩, hn10⟩, ⟨Hr1,
      Hr1, Hr3⟩, hn10⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H10))
  have hx4 : I.root (2 * c * I.root (a * c) 2) 2 ≠ 0 := (L.root_ne_zero Hr3 hn9)
  have hs1 := L.root_sq _ (Hr1)
  have hd1 : c ≠ 0 := H8
  have hs2 := L.root_sq _ Hr3
  have hn11 : (2 * I.root (a * c) 2) ≠ 0 := by
    rw [show (2 * I.root (a * c) 2) = 2 * I.root (a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (hn8)
  have hd2 : (2 * I.root (a * c) 2) ≠ 0 := hn11
  generalize f ^ k1 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (a * c) 2 = X4 at *
  generalize I.root (2 * c * X4) 2 = X5 at *
  obtain rfl : a = X4 ^ 2 / c := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H7).1
  obtain rfl : c = X5 ^ 2 / (2 * X4) := (eq_div_iff hd2).2 (by linear_combination -hs2)
  have hv_hs2 := (div_ne_zero_iff.1 H8).1
  generalize eD1 : X4 + -1 * X5 * X3 + X5 ^ 2 / (2 * X4) * X3 ^ 2 = D1 at *
  generalize eD2 : X4 + X5 * X3 + X5 ^ 2 / (2 * X4) * X3 ^ 2 = D2 at *
  generalize eD3 : X4 ^ 2 / (X5 ^ 2 / (2 * X4)) + X5 ^ 2 / (2 * X4) * X3 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_real : rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_off_all_cuts : rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_04Rule040XPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.conditions rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.body rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.result rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn1, hn2, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ : P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
    rcases hn2 with hn2 | hf0
    · exact L.pow_half_defined_and_pow_eq_sq H hx hn2
    · exact L.pow_half_defined_and_pow_eq_sq_of_factor H hx (N.scale f x m (.inr hf0) hfx).2.1 hn1
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_real : rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real
    root_defined_of_pow_defined_of_not_int_real

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_off_all_cuts : rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex
    root_defined_of_pow_defined_of_not_int_complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.conditions rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.body rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.result rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn1, hn2, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ : P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
    rcases hn2 with hn2 | hf0
    · exact L.pow_half_defined_and_pow_eq_sq H hx hn2
    · exact L.pow_half_defined_and_pow_eq_sq_of_factor H hx (N.scale f x m (.inr hf0) hfx).2.1 hn1
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_real : rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real
    root_defined_of_pow_defined_of_not_int_real

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_off_all_cuts : rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex
    root_defined_of_pow_defined_of_not_int_complex

end

end OSR.Rubi
