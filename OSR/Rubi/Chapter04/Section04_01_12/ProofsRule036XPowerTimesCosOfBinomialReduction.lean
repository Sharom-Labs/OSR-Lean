module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy with NeQ[Multiply[d, n], 0] (numerically checked) -/
def rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)]
  priority := 9097
  description := "rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy with NeQ[Multiply[d, n], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#34"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #34** with `d n ≠ 0`, `n > 0` and `m + 1 > n`: integration by parts, `e^(n-1) (e x)^(m-n+1) x^(n-1) = (e x)^m`. -/
theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.conditions rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "d" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg1 := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
  have hg2 := hc (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_n] at h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_n, hk_m] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg1
    rw [h_n] at hg1
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg1
    exact_mod_cast (hlt _ _).1 h'
  have hjk : j < k + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg2
    rw [h_n, h_m] at hg2
    have h' : I.lt ((j : ℚ) : 𝕜) ((((k + 1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hg2
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_n, e2, e2']
      first | done | (refine ⟨?_, ?_⟩ <;> intro h <;> omega) | (intro h; omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one]
      exact ⟨⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩, hW'⟩,
        fun h => absurd h (by omega), hW'⟩
  · simp only [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ (k - j) * I.sin (env "c" + env "d" * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body = (env "e" * t) ^ k * I.cos (env "c" + env "d" * t ^ j) := by
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, eval, hk_n, hk_m]
    set u := (env "d" * env "n")⁻¹ with hu_def
    have hU : env "d" * env "n" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result) =
        fun w => env "e" ^ (j - 1) * (env "e" * w) ^ (k - j + 1) * I.sin (env "c" + env "d" * w ^ j) * u + -1 * env "e" ^ j * (env "m" + -1 * env "n" + 1) * u * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr hj.le)).const_mul (env "d")).const_add (env "c")
    have hGd := HasDerivAt.comp t (hs _) hin
    have hpow : HasDerivAt (fun w => (env "e" * w) ^ (k - j + 1)) (((k - j + 1 : ℤ) : 𝕜) * (env "e" * t) ^ (k - j + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "e"))
    refine ((((hpow.const_mul (env "e" ^ (j - 1))).mul hGd).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEk : (env "e" * t) ^ k = (env "e" * t) ^ (k - j) * (env "e" * t) * (env "e" ^ (j - 1) * t ^ (j - 1)) := by
      rw [← mul_zpow, ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; ring
    have hE1 : (env "e" * t) ^ (k - j + 1) = (env "e" * t) ^ (k - j) * (env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have hej : env "e" ^ j = env "e" ^ (j - 1) * env "e" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hEk, hE1, hej]
    generalize (env "e" * t) ^ (k - j) = R
    generalize env "e" ^ (j - 1) = ej1
    generalize t ^ (j - 1) = tj1
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (R * env "e" * t * ej1 * tj1 * I.cos (env "c" + env "d" * t ^ j)) * hU

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #34: rewriting as another integral. -/
theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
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

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_complex_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_complex : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_real : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
