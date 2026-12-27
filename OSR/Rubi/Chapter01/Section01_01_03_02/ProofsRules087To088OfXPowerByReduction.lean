module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules083To101OfXPowerAndBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H2, hq1⟩, Hg1⟩ := hc
  obtain rfl : m = -(n * p) - 1 := by linear_combination n * hq1 - (m + 1) * mul_inv_cancel₀ H2
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := (-(n * p) - 1) + 1) (r := P.pow x
      (-(n * p) - 1) * x) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := (-(n * p) - 1) + 1 + -1) (r := P.pow x
      (-(n * p) - 1)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := (-(n * p) - 1) + n) (r := P.pow x n * P.pow x
      (-(n * p) - 1)) 1 1 0 H4 H3
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p *
      (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  have hn1 : (-(n * p) - 1) + 1 ≠ 0 := by
    rw [show (-(n * p) - 1) + 1 = (-1) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨hp4.1, H4, hp6.1⟩, ⟨⟨⟨hp1.1, H4, H5⟩, hn1⟩, hn1⟩, ?_⟩
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize P.pow x (-(n * p) - 1) = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-(n * p) - 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction_holds_real : rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction_holds_complex : rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, hq2⟩, Hg1⟩ := hc
  have H3 : n ≠ 0 := (mul_ne_zero_iff.1 H1).2
  obtain rfl : m = (-1) * 2 * n * p - 1 := by
      linear_combination (2 * n) * hq2 - (m + 1) * mul_inv_cancel₀ H1
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1) (r := P.pow x
      ((-1) * 2 * n * p - 1) * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1 + -1) (r := P.pow x
      ((-1) * 2 * n * p - 1)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := ((-1) * 2 * n * p - 1) + 2 * n) (r := P.pow x
      ((-1) * 2 * n * p - 1) * P.pow x n ^ 2) 1 2 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : ((-1) * 2 * n * p - 1) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * n * p - 1) + 1 = (-2) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨⟨hp4.1, H5, hp7.1⟩, H5, hp8.1⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, H5, H8⟩, hn1⟩, hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (n * p * P.pow x ((-1) * 2 * n * p - 1) * P.pow x n * P.pow
      (a1 + b1 * P.pow x n) p *
    P.pow (a2 + b2 * P.pow x n) p / ((a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) *
        ((-1) * 2 * n * p - 1 + 1))) hq1 ?_
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a1 + b1 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : a2 + b2 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((-1) * 2 * n * p - 1) = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : ((-1) * 2 * n * p - 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction_holds_real : rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction_holds_complex : rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
