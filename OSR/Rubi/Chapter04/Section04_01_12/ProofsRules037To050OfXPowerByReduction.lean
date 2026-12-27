module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SignCalc
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule035XPowerTimesSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule036XPowerTimesCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule045XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule046XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule047XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule048XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule049XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule050XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules029To034OfXPowerBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules037To038OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules043To044OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.conditions rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.body rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.result rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m *
      (e ^ k1 * x ^ k1)) 1 k1 H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hn5 : e ^ k1 * (m + 1) ≠ 0 := by
    rw [show e ^ k1 * (m + 1) = e ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 hn1)) (hn3)
  refine ⟨⟨hp6.1, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn4⟩, hp3.1, hn5⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hn6 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize I.sin (c + d * X2) = X4 at *
  generalize I.cos (c + d * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_real : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.HoldsForAllExponents .real := rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_complex : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.conditions rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.body rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.result rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m *
      (e ^ k1 * x ^ k1)) 1 k1 H1 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hn5 : e ^ k1 * (m + 1) ≠ 0 := by
    rw [show e ^ k1 * (m + 1) = e ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 hn1)) (hn3)
  refine ⟨⟨hp6.1, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn4⟩, hp3.1, hn5⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hn6 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize I.cos (c + d * X2) = X4 at *
  generalize I.sin (c + d * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_real : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.HoldsForAllExponents .real := rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_complex : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.body rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho2, H1⟩ := hc
  have hk1 : 0 < k1 := (S.lt_int 0 k1).1 (by simpa using Hg1)
  have hk2 : k2 < -2 * k1 + 1 := (S.lt_int k2 (-2 * k1 + 1)).1 (by push_cast; simpa using Ho2)
  have H2 : (k2 : 𝕜) + 1 ≠ 0 := by
    have h : k2 + 1 ≠ 0 := by omega
    exact_mod_cast h
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H3)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + 1) = x ^ k2 * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H3) 1 1 (by ring)
      (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1) (r := x ^ k2 * x) (k2 + 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + k2 + 1) = x ^ k1 * x ^ k2 * x := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H3) 1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + 1) (r := x ^ k1 * x ^ k2 * x)
      (k1 + k2 + 1) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 + -1) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H3))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz3)
  have hz4 : x ^ (k1 + k2) = x ^ k1 * x ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H3) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + 1 + -1) (r := x ^ k1 * x ^ k2)
      (k1 + k2) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 + k2) = x ^ k2 * (x ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1)
      (L.pow.ne_zero _ _ H3) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 2 * (k1 : 𝕜)) (r := x ^ k2 * (x ^ k1) ^ 2)
      (2 * k1 + k2) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H5 ⊢
  have hp9 := L.shift (v := I.sin (a + b * x ^ k1)) (e := p + -1 * 1) (r := P.pow (I.sin
      (a + b * x ^ k1)) p * (I.sin (a + b * x ^ k1))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := I.sin (a + b * x ^ k1)) (e := p + -1) (r := P.pow (I.sin
      (a + b * x ^ k1)) p * (I.sin (a + b * x ^ k1))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := I.sin (a + b * x ^ k1)) (e := p + -1 * 1 + -1) (r := P.pow (I.sin
      (a + b * x ^ k1)) p * (I.sin (a + b * x ^ k1) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := I.sin (a + b * x ^ k1)) (e := p + -1 * 2) (r := P.pow (I.sin
      (a + b * x ^ k1)) p * (I.sin (a + b * x ^ k1) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp9.2, hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp8.1, hp2.1, H5⟩, hp8.1, hp2.1, hp12.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp2.1, H5⟩, H2⟩, ⟨⟨hp4.1, hp2.1⟩,
      hp2.1, hp9.1⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.sin (a + b * x ^ k1)) p * (x ^ k1) ^ 2 * x ^ k2 * b ^ 2 * p *
      (k1 : 𝕜) ^ 2 * (p - 1))) / (((k2 : 𝕜) + 1) * I.sin (a + b * x ^ k1) ^ 2 * ((k1 : 𝕜) +
      (k2 : 𝕜) + 1))) (L.fn.cos_sq_eq (a + b * x ^ k1)) ?_
  have hx1 : I.sin (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + 1 = (k2 : 𝕜) + (k1 : 𝕜) + 1 by ring]
  generalize x ^ k2 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.sin (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.cos (a + b * X2) = X5 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : (k2 : 𝕜) + (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_real : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .real := rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_complex : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.body rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho2, H1⟩ := hc
  have hk1 : 0 < k1 := (S.lt_int 0 k1).1 (by simpa using Hg1)
  have hk2 : k2 < -2 * k1 + 1 := (S.lt_int k2 (-2 * k1 + 1)).1 (by push_cast; simpa using Ho2)
  have H2 : (k2 : 𝕜) + 1 ≠ 0 := by
    have h : k2 + 1 ≠ 0 := by omega
    exact_mod_cast h
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H3)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + 1) = x ^ k2 * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H3) 1 1 (by ring)
      (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1) (r := x ^ k2 * x) (k2 + 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + k2 + 1) = x ^ k1 * x ^ k2 * x := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H3) 1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + 1) (r := x ^ k1 * x ^ k2 * x)
      (k1 + k2 + 1) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 + -1) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H3))
      (by ring) (rfl)
  have hz3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H3) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz3)
  have hz4 : x ^ (k1 + k2) = x ^ k1 * x ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H3) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + (k1 : 𝕜) + 1 + -1) (r := x ^ k1 * x ^ k2)
      (k1 + k2) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 + k2) = x ^ k2 * (x ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1)
      (L.pow.ne_zero _ _ H3) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 2 * (k1 : 𝕜)) (r := x ^ k2 * (x ^ k1) ^ 2)
      (2 * k1 + k2) ((L.pow.ne_zero _ _ H3))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H5 ⊢
  have hp9 := L.shift (v := I.cos (a + b * x ^ k1)) (e := p + -1 * 1) (r := P.pow (I.cos
      (a + b * x ^ k1)) p * (I.cos (a + b * x ^ k1))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := I.cos (a + b * x ^ k1)) (e := p + -1) (r := P.pow (I.cos
      (a + b * x ^ k1)) p * (I.cos (a + b * x ^ k1))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := I.cos (a + b * x ^ k1)) (e := p + -1 * 1 + -1) (r := P.pow (I.cos
      (a + b * x ^ k1)) p * (I.cos (a + b * x ^ k1) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := I.cos (a + b * x ^ k1)) (e := p + -1 * 2) (r := P.pow (I.cos
      (a + b * x ^ k1)) p * (I.cos (a + b * x ^ k1) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp9.2, hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp8.1, hp2.1, H5⟩, hp8.1, hp2.1, hp12.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp2.1, H5⟩, H2⟩, ⟨⟨hp4.1, hp2.1⟩,
      hp2.1, hp9.1⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (a + b * x ^ k1)) p * (x ^ k1) ^ 2 * x ^ k2 * b ^ 2 * p *
      (k1 : 𝕜) ^ 2 * (p - 1))) / (((k2 : 𝕜) + 1) * I.cos (a + b * x ^ k1) ^ 2 * ((k1 : 𝕜) +
      (k2 : 𝕜) + 1))) (L.fn.cos_sq_eq (a + b * x ^ k1)) ?_
  have hx1 : I.cos (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + 1 = (k2 : 𝕜) + (k1 : 𝕜) + 1 by ring]
  generalize x ^ k2 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.cos (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.sin (a + b * X2) = X5 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : (k2 : 𝕜) + (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_real : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .real := rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_complex : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

end OSR.Rubi
