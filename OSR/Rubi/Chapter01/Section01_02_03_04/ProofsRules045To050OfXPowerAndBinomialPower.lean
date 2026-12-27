module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules045To054OfXPowerAndBinomialPowerOverBinomialOrTrinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #43: rewriting as another integral. -/
theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.conditions
      rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.body rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.result
      rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz6 : a + b * W4 + c * W3 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting_holds_real : rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting_holds_complex : rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule047XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.3.4 #44: rewriting as another integral. -/
theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.conditions
      rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.body rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.result
      rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (d + e * P.pow t n) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W4 = z3 at *
  generalize hz5 : a + c * W3 = z5 at *
  field_simp

theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting_holds_real : rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting_holds_complex : rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule048XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.conditions rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.body rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.result rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  exact ⟨⟨⟨H10, H11, H12⟩, ⟨H11, H14⟩, H15⟩, rfl⟩

theorem rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting_holds_real : rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting_holds_complex : rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule045XPowerTimesBinomialPowerOverTrinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.conditions rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.body rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.result rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, rfl⟩

theorem rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting_holds_real : rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting_holds_complex : rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule046XPowerTimesBinomialPowerOverBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.conditions rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.body rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.result rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, Hg2, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 H13 ⊢
  have hp5 := L.shift (v := d + e * x ^ k1) (e := q + -1 * 1) (r := P.pow (d + e * x ^ k1) q
      * (d + e * x ^ k1)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp1.1⟩, hp1.1, hp5.1⟩, ⟨⟨hp4.1, hp1.1, hp5.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩, H13⟩,
      ⟨⟨hp3.1, pow_ne_zero _ (H7)⟩, hp3.1, pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : d + e * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion_holds_real : rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion_holds_complex : rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule049XPowerTimesBinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.conditions rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.body rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.result rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : f ^ (2 * k1) = (f ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := 2 * (k1 : 𝕜)) (r := (f ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : f ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (f * x) ^ (-(2 * k1)) = ((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := f * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (f * x) m
      * (((f ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 H10 ⊢
  refine ⟨⟨⟨hp4.1, hp1.1, H8⟩, ⟨hp4.1, hp1.1, H8⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1, H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (d + e * X2) q = X4 at *
  generalize eD1 : a + c * X2 ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion_holds_real : rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion_holds_complex : rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule050XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
