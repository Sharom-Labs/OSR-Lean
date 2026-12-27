module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_04.Lemmas.InverseBounds -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule013QuadraticBinomialPowerTimesLinearInArctanhReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule014QuadraticBinomialPowerTimesLinearInArccothReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule025OfPowerOfLinearInArctanhAndSqrtQuadraticBinomialBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule033QuadraticBinomialPowerTimesLinearInArctanhReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule034QuadraticBinomialPowerTimesLinearInArccothReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules005To012OfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules035To036OfQuadraticBinomialToThreeHalvesByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules038To039OfQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules041To052WithPowersOfQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules053To054OfXPowerAndQuadraticBinomialByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules056To057OfQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules058To061ByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules062To063ByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules064To067 -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules068To069OfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules071To072OfXSquaredAndQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules075To076OfXPowerAndQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Hg1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp2.1, H2, H3⟩, ⟨⟨⟨⟨H1, hn3⟩, ⟨H1, H2, H3⟩, hn4⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 2 * q + 1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Hg1, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨⟨hp5.1, ⟨H2, H3⟩, H4⟩, hp5.1, ⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H1, ⟨H2, H3⟩, hp1.1⟩, hn3⟩, ⟨H1,
      ⟨H2, H3⟩, H4⟩, hn4⟩, hn4⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2))
      (hn4)⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H3 rfl, fun _ => FunctionHasDerivativeAt.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : 2 * q + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 4 * c * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c * d * (q + 1) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn2 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn4 : 4 * c ^ 3 * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c ^ 3 * d * (q + 1) ^ 2 = 4 * d * (q + 1) ^ 2 * c ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hn2))
        (pow_ne_zero _ hn3)
  have hn5 : 2 * c ^ 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * c ^ 2 * d * (q + 1) = 2 * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn3)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hq1, hq2, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, H3, H4⟩, ⟨⟨⟨⟨⟨H1, hp1.1⟩, hn4⟩, ⟨⟨hp2.1, hp1.1⟩, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn7 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn7))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end OSR.Rubi
