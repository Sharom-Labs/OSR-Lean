module

public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule035XPowerTimesSinOfBinomialReduction
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule036XPowerTimesCosOfBinomialReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Monomial integration by parts with arbitrary order difference -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The sign of the order difference does not enter integration by parts. -/
def rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate with
  id := "integration.rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33"
  conditions := [.int (.var "n"), .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)] }

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.conditions
      rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.result
      rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq_add_int (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["d", "e"] : List String) then 1 else if s = "n" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["d", "e"] : List String) then 1 else if s = "n" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- The sign of the order difference does not enter integration by parts. -/
def rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate with
  id := "integration.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34"
  conditions := [.int (.var "n"), .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)] }

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.conditions
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.body rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.result
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq_add_int (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["d", "e"] : List String) then 1 else if s = "n" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["d", "e"] : List String) then 1 else if s = "n" then -1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyWithWrittenDivisors, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

end OSR.Rubi
