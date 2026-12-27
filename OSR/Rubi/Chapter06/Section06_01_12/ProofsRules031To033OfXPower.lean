module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    ring_nf

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    ring_nf

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.12 #29: splitting into two integrals. -/
theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.conditions
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.body rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.result
      rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_real : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_complex : rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule031XPowerTimesSinhOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 6.1.12 #30: splitting into two integrals. -/
theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.conditions
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.body rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.result
      rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_real : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_complex : rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule032XPowerTimesCoshOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.conditions rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.body rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.result rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := -(k1 : 𝕜)) (r := (x ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 ⊢
  have hp6 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b
      * x ^ k1)) (e := (k2 : 𝕜)) (r := I.fn .sinh (a + b * x ^ k1) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz4 : I.fn .sinh (a + b * x ^ k1) ^ (k2 - 1) = I.fn .sinh (a + b * x ^ k1) ^ k2
      * (I.fn .sinh (a + b * x ^ k1))⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b
      * x ^ k1)) (e := (k2 : 𝕜) + -1) (r := I.fn .sinh (a + b * x ^ k1) ^ k2 * (I.fn .sinh (a + b
      * x ^ k1))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hp8 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (a + b * x ^ k1)) (e := (k2 : 𝕜) + -1
      * 1) (r := I.fn .sinh (a + b * x ^ k1) ^ k2 * (I.fn .sinh (a + b
      * x ^ k1))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp6.2, hp7.2, hp8.2]
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn1 : ((k1 : 𝕜) + -1 * 1) * (x ^ k1 * x⁻¹) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * 1) * (x ^ k1 * x⁻¹) = (((k1 : 𝕜) - 1)
        * x ^ k1) / (x) by (generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))))
        ((L.pow.ne_zero _ _ H5))
  have hn2 : (k1 : 𝕜) + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  refine ⟨⟨⟨⟨hp2.1, L.sinh_defined _⟩, hp8.1⟩, hp2.1, L.cosh_defined _⟩, ⟨⟨⟨⟨hp2.1,
      L.sinh_defined _⟩, hp6.1⟩, hp3.1, hn1⟩, hn2⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx3 : I.fn .sinh (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k1 = X1 at *
  generalize I.fn .sinh (a + b * X1) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize I.fn .cosh (a + b * X1) = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_real : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .real := rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_complex : rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_01_12Rule033XPowerTimesPowerOfSinhOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
