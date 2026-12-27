module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #17: rewriting as another integral. -/
theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #18: rewriting as another integral. -/
theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.conditions rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.body rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.result rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize I.fn .cosh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_real : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.HoldsForAllExponents .real := rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_complex : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.conditions rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.body rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.result rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize I.fn .sinh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_real : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.HoldsForAllExponents .real := rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_complex : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
