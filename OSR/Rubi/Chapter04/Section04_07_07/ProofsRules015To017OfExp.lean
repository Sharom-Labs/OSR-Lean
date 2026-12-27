module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.SampleValues
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_07Rule017ExpTimesSecPowerReduction_holds_real_integer_exponents : rubi04_07_07Rule017ExpTimesSecPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_07Rule017ExpTimesSecPowerReduction.conditions rubi04_07_07Rule017ExpTimesSecPowerReduction.body rubi04_07_07Rule017ExpTimesSecPowerReduction.result rubi04_07_07Rule017ExpTimesSecPowerReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n6 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n7 : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n8 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hk : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (env "c" * (env "a" + env "b" * w)) = some k := hF.mono fun w hw => by
    simp only [rubi04_07_07Rule017ExpTimesSecPowerReduction, Defined] at hw
    obtain ⟨n, hn, -⟩ := hw.1.2.2
    exact ⟨n, by simpa [eval, FieldInterpretation.real] using hn⟩
  have hcb := Toolkit.slope_eq_zero_of_eventually_intValue hk
  have hlin : ∀ w : ℝ, env "c" * (env "a" + env "b" * w) = env "c" * env "a" := fun w => by
    linear_combination w * hcb
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, intValue? (env "c" * env "a") = some k := by
    have := hk.self_of_nhds; rwa [hlin] at this
  have hbc : env "b" * env "c" = 0 := by linear_combination hcb
  have hbc2 : env "b" ^ 2 * env "c" ^ 2 = 0 := by rw [← mul_pow, hbc]; ring
  have hcd := hc _ List.mem_cons_self
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at hcd
  have hcn := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcn
  have hkb : 1 < kn := by exact_mod_cast hcn
  have hcm := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkn] at hcm
  have hk2 : kn ≠ 2 := by intro h; apply hcm; rw [h]; norm_num
  have hn0 : ¬ env "n" = 0 := by rw [hkn]; norm_cast; omega
  have hn1 : ¬ env "n" + 1 = 0 := by rw [hkn]; norm_cast; omega
  have hn2 : ¬ env "n" + 2 = 0 := by rw [hkn]; norm_cast; omega
  have hnm1 : ¬ env "n" + -1 = 0 := by rw [hkn]; norm_cast; omega
  have hnm2 : ¬ env "n" + -2 = 0 := by rw [hkn]; norm_cast; omega
  have hcd' := hcd.2
  rw [hbc2] at hcd'
  have he : ¬ env "e" = 0 := by intro h; apply hcd'; rw [h]; ring
  have hF0 := hcd.1
  have ha1 : ¬ kn ≤ 1 := by omega
  have ha2 : ¬ kn < 1 := by omega
  have ha3 : ¬ kn < 0 := by omega
  have ha4 : ¬ kn - 2 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule017ExpTimesSecPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, RealFunctions.sec, RealFunctions.csc] at hw ⊢
    tauto
  · simp only [rubi04_07_07Rule017ExpTimesSecPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n2, n3, n4, n5, n6, n7, n8, hlin, hk0, hbc, hbc2, RealFunctions.sec, RealFunctions.csc] at ht hΦ ⊢
    have hu : HasDerivAt (fun v : ℝ => env "d" + env "e" * v) (env "e") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "e")).const_add (env "d")
    have hS := (Real.hasDerivAt_sin _).comp t hu
    have hC := (Real.hasDerivAt_cos _).comp t hu
    have hB : Real.cos (env "d" + env "e" * t) ≠ 0 := ht.2.1
    have hP := (hasDerivAt_zpow (1 - kn) _ (Or.inl hB)).comp t hC
    refine HasDerivAt.congr_deriv ((((hP.const_mul _).mul hS).mul_const _).add (hΦ.const_mul _)) ?_
    simp only [Function.comp_def]
    rw [hkn]
    have r0 : (kn : ℝ) ≠ 0 := by norm_cast; omega
    have r1 : (kn : ℝ) + 1 ≠ 0 := by norm_cast; omega
    have r2 : (kn : ℝ) + -1 ≠ 0 := by norm_cast; omega
    have r3 : (kn : ℝ) + -2 ≠ 0 := by norm_cast; omega
    have hr := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    simp only [zpow_sub₀ hB, zpow_add₀ hB, zpow_neg, zpow_one, zpow_ofNat]
    have hP0 : Real.cos (env "d" + env "e" * t) ^ kn ≠ 0 := zpow_ne_zero _ hB
    generalize Real.cos (env "d" + env "e" * t) ^ kn = P at *
    push_cast
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    generalize env "F" ^ k0 = K
    field_simp
    linear_combination (K*((kn:ℝ) - 1)) * hr

end

section
open OSR OSR.Calculus

/-- `rubi477r15` with the condition `e ≠ 0`. -/
def rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate : CalculusRule :=
  { rubi04_07_07Rule015ExpTimesSecPowerClosedForm with
    id := rubi04_07_07Rule015ExpTimesSecPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2))) (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 2)))) (.int 0),
    .ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.7 #15: closed form. -/
theorem rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.conditions
      rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.body
        rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate, rubi04_07_07Rule015ExpTimesSecPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, he1⟩, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + (-2)) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n /
    (I.fn UnaryOperation.sec (d + e * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + (-1)) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n /
    (I.fn UnaryOperation.sec (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + (-1)) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_off_all_cuts : rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_complex : rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- With `e = 0` the result of 4.7.7 #17 divides by zero, while the integrand can be defined. -/
theorem rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (env : String → 𝕜)
    (hcs : ∀ c ∈ rubi04_07_07Rule017ExpTimesSecPowerReduction.conditions, ConditionHoldsWithPowers I P env c) (he : env "e" = 0)
    (hF : ∀ᶠ v in 𝓝 (0 : 𝕜), DefinedWithPowers I P (Function.update env "x" v)
      rubi04_07_07Rule017ExpTimesSecPowerReduction.body) :
    ¬ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule017ExpTimesSecPowerReduction.conditions
      rubi04_07_07Rule017ExpTimesSecPowerReduction.body rubi04_07_07Rule017ExpTimesSecPowerReduction.result
      rubi04_07_07Rule017ExpTimesSecPowerReduction.integrals := by
  intro h
  have h0 : ¬P.powDefined (0 : 𝕜) (-1) := fun h => K.ne_zero _ _ h rfl
  have h1 := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers I P (Function.update env "x" 0)
    (rubi04_07_07Rule017ExpTimesSecPowerReduction.integrals.map Prod.snd).head! * v) (by
      intro i hi
      simp only [rubi04_07_07Rule017ExpTimesSecPowerReduction, List.mem_singleton] at hi
      subst hi
      simpa [rubi04_07_07Rule017ExpTimesSecPowerReduction] using (hasDerivAt_id' (0 : 𝕜)).const_mul
        _)).1.self_of_nhds
  simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, he, h0] at h1

/-- 4.7.7 #17 fails at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result divides by
`e`. -/
theorem rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_real : ¬rubi04_07_07Rule017ExpTimesSecPowerReduction.HoldsForAllExponents .real := by
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real env ?_ (by simp [env]) ?_
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℝ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.real.powDefined 2 v := Or.inl two_pos
    have hz : (1 / Real.cos 0) ≠ 0 := by simp
    have h3 := PowerDerivativeLaws.real.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.real, RealFunctions.sec]
    exact ⟨h2, by simpa using h3⟩

/-- 4.7.7 #17 fails over `ℂ` at `F = 2`, `b = c = 1`, `d = 0`, `n = 3`, `a = e = 0`: the result
  divides by
`e`. -/
theorem rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_off_all_cuts : ¬rubi04_07_07Rule017ExpTimesSecPowerReduction.HoldsOffAllCuts .complex :=
  by
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "b" ∨ s = "c" then 1 else
    if s = "d" then 0 else if s = "n" then 3 else 0
  refine rubi04_07_07Rule017ExpTimesSecPowerReduction_not_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex env ?_ (by simp [env])
    ?_
  · have hl : Complex.log 2 ≠ 0 := Toolkit.complex_log_two_ne_zero
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env, hl]
    norm_num
    have i2 : ∃ k : ℤ, intValue? (2 : ℂ) = some k ∧ 0 ≤ k :=
      ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩
    exact ⟨Or.inl (i2.imp fun _ h => h.1), i2⟩
  · refine Filter.Eventually.of_forall fun v => ?_
    have h2 : PowerExtension.complex.powDefined 2 v := Or.inl (Or.inl (by norm_num))
    have hz : (1 / Complex.cos 0) ≠ 0 := by simp
    have h3 := PowerDerivativeLaws.complex.int_defined _ (3) hz
    push_cast at h3
    simp [rubi04_07_07Rule017ExpTimesSecPowerReduction, DefinedWithPowers, evalWithPowers, env, Function.update, FieldInterpretation.complex,
      ComplexFunctions.sec]
    exact ⟨h2, by simpa using h3⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_07Rule015ExpTimesSecPowerClosedForm_holds_complex : rubi04_07_07Rule015ExpTimesSecPowerClosedForm.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate) rfl []
    (by simp [rubi04_07_07Rule015ExpTimesSecPowerClosedForm, rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate]) (by simp)
    rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_holds_off_all_cuts
