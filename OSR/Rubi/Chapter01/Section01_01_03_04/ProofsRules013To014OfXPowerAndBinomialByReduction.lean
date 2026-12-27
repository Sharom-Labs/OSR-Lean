module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.conditions rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.body rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.result rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, Ho2, Ho3, Ho4, Ho5, -, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H2 H11
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H11
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n
      * P.pow x n)) 1 1 0 H10 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : m + 1 ≠ 0 := fun h0 => Ho3.elim (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; ring))) (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; linear_combination (1) * h0)))
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H2)) (hn1)
  have hn3 : a * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * P.pow e n * (m + 1) = P.pow e n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.pow_ne hsc1.1)) (H4)) (hn1)
  refine ⟨⟨hp4.1, H11, H12⟩, ⟨⟨⟨hp1.1, H11, hp5.1⟩, hn2⟩, hsc1.1, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_04Rule013XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, Ho1, Ho2, Ho3, Ho4, Ho5, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H12, H13, H14⟩, H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hsd1 := S.scale (e) (x) _ Ho1 H1 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := e * x) (e := m + n) (r := P.pow (e * x) m * (P.pow e n * P.pow x (n
      * 2⁻¹) ^ 2)) 1 1 0 H12 hsd1
      rfl (by push_cast; ring) (by rw [hsc1.2, hp1.2]; simp only [zpow_ofNat, pow_zero, pow_one,
          mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  have hn1 : m + 1 ≠ 0 := fun h0 => Ho3.elim (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; ring))) (fun Ho3' => Ho4.elim
      (fun Ho4' => O.combination _ _ _ _ 1 0 0 (by decide) Ho4' Ho4'
      (by push_cast; linear_combination (-1) * h0)) (fun Ho4' => O.combination _ _ _ _ 1 1 0
      (by decide) Ho4' Ho3' (by push_cast; linear_combination (1) * h0)))
  have hn2 : -(a2 * b1) / b2 * a2 * e * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * e * (m + 1) = ((-1) * b1 * e * (m + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1))
        (hn1)) (pow_ne_zero _ H7)) (H8)
  have hn3 : -(a2 * b1) / b2 * a2 * P.pow e n * (m + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * P.pow e n * (m + 1) = ((-1) * P.pow e n * b1 * (m + 1)
        * a2 ^ 2) / (b2) by (generalize P.pow e n = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        ((L.pow_ne hsc1.1))) (H4)) (hn1)) (pow_ne_zero _ H7)) (H8)
  refine ⟨⟨⟨hp5.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨hp2.1, H13, hp6.1⟩, H13, hp7.1⟩, hn2⟩, hsc1.1, hn3⟩,
      ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.pow_ne hsc1.1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X4 at *
  generalize P.pow (a2 + b2 * X1) p = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_04Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
