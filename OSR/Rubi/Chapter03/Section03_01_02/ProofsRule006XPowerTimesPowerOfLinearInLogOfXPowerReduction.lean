module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, d, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9075
  description := "rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, d, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #6** with `b d n (p + 1) ≠ 0` and `p < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (env "b" * env "d" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hg
    rw [hp] at hg
    exact_mod_cast hg
  have hkm1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : intValue? (env "p" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hkp0' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      (k < 0 → env "d" * w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j ∧ (q < 0 → (env "a" + env "b" * Real.log (env "c" * w ^ j)) ≠ 0) := by
    intro w h
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
    exact ⟨fun hk => by simpa using h.1 hk, h.2.1.1, h.2.1.2, h.2.2⟩
  have ht := hD t hF.self_of_nhds
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1]
    first
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => absurd h (by omega)⟩
      | exact ⟨fun hk => by simpa using h1 hk, ⟨h2, h3⟩, fun h => h4 (by omega)⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, h4⟩, hW1'⟩, hW2⟩
      | exact ⟨⟨⟨fun hk => by simpa using h1 (by omega), ⟨h2, h3⟩, fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hdt, -, hc0, hL⟩ := ht
    set u1 := (env "b" * env "d" * env "n" * (env "p" + 1))⁻¹ with hu1_def
    set u2 := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu2_def
    have hU1 : env "b" * env "d" * env "n" * (env "p" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "b" * env "n" * (env "p" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, hkp1, hkp0, hkp0']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q := by
      simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkn]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (q + 1) * u1 + -1 * (env "m" + 1) * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm1, hkn, hkp1, hkp, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hz0 : (env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hdt h)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hPd : HasDerivAt (fun w => (env "d" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "d" * t) ^ (k + 1 - 1) * (env "d" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "d"))
    have hLd := (hasDerivAt_zpow (q + 1) _ (Or.inl (hL (by omega)))).comp t hd1
    refine (((hPd.mul hLd).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" * t) ^ k = Pk
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q = Y
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hp, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (Pk * Y + Pk * Lq1 * ((k : ℝ) + 1) * u2) * hU1 +
      (-(Pk * Lq1 * ((k : ℝ) + 1) * env "d" * u1)) * hU2 + (Pk * Y * ((q : ℝ) + 1) * env "b" * env "d" * u1) * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.2 #6: raising `p` by 1. -/
theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
