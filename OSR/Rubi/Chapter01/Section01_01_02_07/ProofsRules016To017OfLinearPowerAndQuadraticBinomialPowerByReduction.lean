module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Hg1, -, -, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := (k1 : 𝕜) / 2 + -1
      * 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((k1 : 𝕜) / 2) * (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, mul_ne_zero (H3) (H1)⟩,
      mul_ne_zero (pow_ne_zero _ (H3)) (H1)⟩, ?_⟩
  have hx1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : n + 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule016LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Ho1, Hg1, Ho2, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(c * d ^ 2) / e ^ 2) * e * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * e * ((k1 : 𝕜) / 2 + 1) = ((-1) * c * ((k1 : 𝕜) + 2)
        * d ^ 2) / (e) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2))
        (pow_ne_zero _ H1)) (H2)
  have hn4 : 2 * (-(c * d ^ 2) / e ^ 2) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * ((k1 : 𝕜) / 2 + 1) = ((-1) * c * ((k1 : 𝕜) + 2)
        * d ^ 2) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2))
        (pow_ne_zero _ H1)) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H6, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
