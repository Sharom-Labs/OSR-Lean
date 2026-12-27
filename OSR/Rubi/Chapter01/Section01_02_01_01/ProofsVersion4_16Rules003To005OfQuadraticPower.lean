module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRules001To025AndVersion4_16Rules003To005OfQuadraticPower -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.conditions rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.body rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.result
        rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, ⟨k1, hi1⟩, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 4 := by linear_combination (1 / 4) * hi1
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) / 4 + -1) (r := P.pow
      (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) / 4 + -1 * 1) (r := P.pow
      (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 3 2 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * c * (2 * ((k1 : 𝕜) / 4) + 1) ≠ 0 := by
    rw [show 2 * c * (2 * ((k1 : 𝕜) / 4) + 1) = c * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn3 : 2 * ((k1 : 𝕜) / 4) + 1 ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 4) + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x + c * x ^ 2) ((k1 : 𝕜) / 4) = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 4) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_real : rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_complex : rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.conditions rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.body rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.result
        rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hp1 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) (e := p + -1) (r := P.pow
      (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p * (-b ^ 2 /
      ((-1) * 4 * c) + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn2 : 2 * p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination (1 / 2) * h)
  have hn3 : 2 * c * (2 * p + 1) ≠ 0 := by
    rw [show 2 * c * (2 * p + 1) = 2 * c * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨hF, hn3⟩, ?_⟩
  have hx1 : -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn4 : 2 * p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_real : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.HoldsForAllExponents .real :=
    (rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_complex : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end OSR.Rubi
