module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.result rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_real_integer_exponents : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.conditions rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #7: splitting into two integrals. -/
theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.conditions
      rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result
      rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbb.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_real : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_complex : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.4 #6: rewriting as another integral. -/
theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.conditions
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.body rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.result
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi] with x hba hbb hbc hbd hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (-(a + b * W5)⁻¹ ^ 2) = (1 + (-(a + b * W5) ^ 2)) * (-((a + b * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W5) ^ 2) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(a + b * W5) ^ 2) = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_real : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_complex : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

end OSR.Rubi
