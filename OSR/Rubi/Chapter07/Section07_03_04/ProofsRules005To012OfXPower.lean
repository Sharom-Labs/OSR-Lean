module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion_holds_real_integer_exponents : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.conditions rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.result rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    tauto
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      tauto
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0, hf0]
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
    ring

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    tauto
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      tauto
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0, hf0]
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #25: splitting into two integrals. -/
theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_real : rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .real := rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.conditions rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.body rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.result rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_real : rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .real := rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_complex : rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
