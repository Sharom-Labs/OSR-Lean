module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.conditions rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.body rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.result rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "c") + (env "b" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.conditions rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.body rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.result rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "c") + (env "b" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_02_01Rule010LinearInTanOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #16: splitting into two integrals. -/
theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.conditions
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.body rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.result
      rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (m + 1) = P.pow (b * I.tan (e + f * t)) m *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (m + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : c ^ 2 + d ^ 2 = w1 at *
  field_simp

theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_real : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule019TanPowerTimesLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have he : env "c" ^ 2 + env "d" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 2) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "c") (by decide) (by decide)) (.var (m :=
      "d") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "d") (by decide) (by decide)) h0d _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "c" + env "d" * I.tan u) * (env "d" ^ 2 + env "c" * (env "d" * I.tan u)) = env
      "c" * env "d" ^ 2 * I.cos u ^ (-2 : ℤ) := by
      linear_combination env "d" * I.tan u * he + env "c" * env "d" ^ 2 * hq0
    have hr0 : (env "c" + env "d" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (mul_ne_zero h0c (pow_ne_zero 2 h0d)) (zpow_ne_zero _
      hcos))
    refine ⟨hcos, hcos, (env "c" + env "d" * I.tan u), (env "c" * env "d" ^ 2), 1, hr0,
      (mul_ne_zero h0c (pow_ne_zero 2 h0d)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb
      hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "d" * I.tan u) (env "d" * I.tan u) (one_mul _)
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (P.pow (env "d") ((2 : ℤ) : 𝕜) + (env "c" * (env "d" * I.tan u))) = N.monomial (-1) 1 (-2)
      0 := N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat, K.pow_two]
          linear_combination env "d" * I.tan u * he)
      hq
    have g2 : (env "c" + (env "d" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "c" + (env "d" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_monomial_right vg2 (.of_equalValues (.pow (.of_value ⟨trivial, ⟨⟨trivial,
      ((ConstantValue.inv K (.var (m := "d") (by decide) (by decide)) h0d) _ (.update (x := "x") (N := "I1")
      _)).1⟩, trivial⟩⟩ (.trans (show (env "a" + ((env "b" * P.pow (env "d") ((-1 : ℤ) : 𝕜)) * (env
      "d" * I.tan u))) = (env "a" + (env "b" * I.tan u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "a" + (env "b" * I.tan w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K ⟨⟨(definedWithPowers_square trivial), ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
