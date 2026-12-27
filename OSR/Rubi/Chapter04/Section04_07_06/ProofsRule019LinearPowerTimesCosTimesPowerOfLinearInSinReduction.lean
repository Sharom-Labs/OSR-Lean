module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked) -/
def rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9013
  description := "rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.6 #16** with `b d (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "d" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body → (j < 0 → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩
  · simp only [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * env "d" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * env "d" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result) =
        fun w => 1 * (env "e" + env "f" * w) ^ k * (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ^ (j + 1) * u + -1 * env "f" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => (env "a" + env "b" * I.sin (env "c" + env "d" * w))) (env "b" * (I.cos (env "c" + env "d" * t) * env "d")) t := by
      have := (HasDerivAt.comp t (hs _) hlinA).const_mul (env "b") |>.const_add (env "a")
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul (1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "e" + env "f" * t) ^ (k - 1) = P
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "e" + env "f" * t) * I.cos (env "c" + env "d" * t)) * hU

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.6 #16: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (c + d * t)) (n + 1) = P.pow (a + b * I.sin (c + d * t)) n *
    (a + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.sin (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_complex : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_real : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents
