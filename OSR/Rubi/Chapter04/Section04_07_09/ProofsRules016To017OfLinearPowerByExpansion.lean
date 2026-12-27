module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion with NeQ[a, 0] (numerically checked) -/
def rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9039
  description := "rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion with NeQ[a, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:16" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.result rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hab : env "a" ^ 2 = env "b" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h
    linear_combination h
  have hD0 : env "a" + env "b" * Real.sin (env "c" + env "d" * t) ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n] at h
    tauto
  have ha : env "a" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hb : env "b" ≠ 0 := by
    intro h0; apply hD0; rw [h0] at hab ⊢; have : env "a" = 0 := by nlinarith
    rw [this]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    first | tauto | (refine ⟨?_, fun h => absurd h (by omega)⟩; tauto) | (simp only [(Real.cosh_pos _).ne', not_false_eq_true, implies_true, and_true, true_and] at hw ⊢; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m, hk_n, n1, n2, n3, n4, n5, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add ((hΦ2.const_mul _).neg)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    have hB : Real.cos (env "c" + env "d" * t) ≠ 0 := by first | assumption | tauto | (intro h; simp_all)
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ht ⊢
    generalize Real.cos (env "c" + env "d" * t) ^ kn = P at *
    generalize (env "e" + env "f" * t) ^ km = M at *
    generalize Real.sin (env "c" + env "d" * t) = S at *
    generalize Real.cos (env "c" + env "d" * t) = C at *
    field_simp
    linear_combination (-M*env "a"*env "b"/P) * hrel + (-M*S/P) * hab

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #16** with `a ≠ 0`, `m > 0` and `n > 0`: with `sin = tan cos`, `tan / (a + b cos) = tan/a - (b/a) sin / (a + b cos)`.** -/
theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (htan : ∀ u : 𝕜, I.tanDefined u → I.tan u * I.cos u = I.sin u) :
    ReductionHolds I "x" rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.conditions rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.body rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.result rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ha0 : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hp_m : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have hg_n := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hp_n : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_n
    rw [h_n] at hg_n
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_n
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at h0
  have htd : I.tanDefined (env "c" + env "d" * t) := by tauto
  have hA0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 := by tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, hk_m, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨hw.1.1, hw.1.2.1, fun h => absurd h (by omega)⟩, hw.2⟩
        | exact ⟨⟨hw.1.1.1, fun h => absurd h (by omega)⟩, hw.1.2.1, fun h => absurd h (by omega)⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => absurd h (by omega)⟩, hw.1.2.1, fun h => absurd h (by omega)⟩, hw.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, ha0]
  · simp only [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (((env "e" + (env "f" * t)) ^ k * I.tan (env "c" + (env "d" * t)) ^ j)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((((env "e" + (env "f" * t)) ^ k * I.sin (env "c" + (env "d" * t))) * I.tan (env "c" + (env "d" * t)) ^ (j + ((-1) * 1))) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, e1, e1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.body = (((env "e" + (env "f" * t)) ^ k * I.tan (env "c" + (env "d" * t)) ^ j) * (env "a" + (env "b" * I.cos (env "c" + (env "d" * t))))⁻¹) := by
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, eval, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.result) =
        fun w => (((1 * (env "a")⁻¹) * Φ "I1" w) + ((((-1) * env "b") * (env "a")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hs_j : I.tan (env "c" + env "d" * t) ^ j = I.tan (env "c" + env "d" * t) ^ (j - 1) * I.tan (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hs_j, show j + -1 * 1 = j - 1 by ring]

    have hts := htan _ htd
    have hAA : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) * (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ hA0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha0
    generalize (env "e" + env "f" * t) ^ k = P
    generalize I.tan (env "c" + env "d" * t) ^ (j - 1) = Tn1
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t))⁻¹ = Ai at hAA ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    linear_combination (P * Tn1) * ((I.tan (env "c" + env "d" * t) * Ai) * haa - (I.tan (env "c" + env "d" * t) * ai) * hAA + (env "b" * ai * Ai) * hts)

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.Holds .real :=
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff (fun u hu => by
    show Real.tan u * Real.cos u = Real.sin u
    rw [Real.tan_eq_sin_div_cos]; exact div_mul_cancel₀ _ hu)

theorem rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate.Holds .complex :=
  rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff (fun u hu => by
    show Complex.tan u * Complex.cos u = Complex.sin u
    rw [Complex.tan]; exact div_mul_cancel₀ _ hu)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.9 #17: splitting into two integrals. -/
theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.conditions
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.body rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.result
      rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (c + d * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdftan := hb2.mono fun x h => fc.tan_of _ (fc.sec_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sec (c + d * t)) (n + 1) = P.pow (I.fn UnaryOperation.sec (c + d * t)) n *
    (I.fn UnaryOperation.sec (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 2) = W1 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow ((I.cos (c + d * t))⁻¹) n = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hz4 : a + b * sn1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_real : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_complex : rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule017LinearPowerTimesSecPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion_holds_complex_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansion, rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule016LinearPowerTimesTanPowerOverLinearInCosExpansionNondegenerate_holds_real_integer_exponents
