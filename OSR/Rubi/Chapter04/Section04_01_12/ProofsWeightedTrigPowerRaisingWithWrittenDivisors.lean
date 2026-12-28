module

public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule047XPowerTimesPowerOfSinOfBinomialReduction
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule048XPowerTimesPowerOfCosOfBinomialReduction
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule057XPowerTimesPowerOfSinOfBinomialReduction
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule058XPowerTimesPowerOfCosOfBinomialReduction
public import OSR.FractionalPower.PrincipalValues.Statement
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Weighted trigonometric power reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written scalar divisors suffice for the weighted recurrence. -/
def rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionNondegenerate with
  id := "integration.rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:53"
  conditions := [.ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.conditions
      rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.result
      rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hn5 := pow_ne_zero 2 hn2
  have hn6 := pow_ne_zero 2 hn3
  have hn8 : ¬p + 2 = 0 := by intro h; apply hn1; linear_combination h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n))
    hd4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then 0 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, hpos, ne_of_gt hpos]



theorem rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then 0 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule057XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.sin 1).re := by rw [← Complex.ofReal_one, Complex.sin_ofReal_re]; exact hpos
  tauto

/-- The written scalar divisors suffice for the weighted recurrence. -/
def rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate with
  id := "integration.rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:54"
  conditions := [.ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.conditions
      rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.result
      rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hn5 := pow_ne_zero 2 hn2
  have hn6 := pow_ne_zero 2 hn3
  have hn8 : ¬p + 2 = 0 := by intro h; apply hn1; linear_combination h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n))
    hd4.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + 2) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then 0 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  have hpos : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, hpos, ne_of_gt hpos]



theorem rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then 0 else if s ∈ (["b", "m", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  have hpos : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule058XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane, Complex.slitPlane,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.cos 1).re := by rw [← Complex.ofReal_one, Complex.cos_ofReal_re]; exact hpos
  tauto

end OSR.Rubi
