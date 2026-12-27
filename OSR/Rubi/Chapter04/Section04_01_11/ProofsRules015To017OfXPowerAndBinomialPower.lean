module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #17: rewriting as another integral. -/
theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.conditions
      rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.result
      rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.conditions rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.body rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.result rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_real : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.HoldsForAllExponents .real := rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_complex : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.conditions rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.body rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.result rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_real : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .real := rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_complex : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
