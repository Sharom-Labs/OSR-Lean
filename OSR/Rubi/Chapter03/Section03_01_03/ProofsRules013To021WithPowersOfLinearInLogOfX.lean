module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9103
  description := "rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:10" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.3 #10** with `2 d (q + 1) ≠ 0` and `q < -1`, over ℝ: `2 (q + 1) ((d + e x²) - e x²) = 2 (q + 1) d`. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkn, h2] at h
    first | exact ⟨h.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1 (by omega), h.2⟩
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨h1, h3, h4⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, e2, h2]
      first | exact fun _ => h1 | exact ⟨fun _ => h1, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkn, h2, hm1]
    exact ⟨⟨fun _ => h1, h3, h4⟩, by simpa using hW'⟩
  · simp only [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (l + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, e2, h2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, e2, hkn, h2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body = (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkq, hkn, h2]
    set u := (2 * env "d" * (env "q" + 1))⁻¹ with hu_def
    have hU : (2 * env "d" * (env "q" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * w * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + env "b" * env "n" * u * Φ "I1" w +
          (2 * env "q" + 3) * u * Φ "I2" w := by
      funext w
      simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e2, hkn, h2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine ((((((hasDerivAt_id' t).const_mul (-1)).mul hQp).mul hd1).mul_const u).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [h_q, h_n] at hU ⊢
    push_cast
    linear_combination (V * (env "a" + env "b" * Lg)) * hU - (V * (env "d" + env "e" * t ^ 2) * env "b" * u) * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.3 #15: rewriting as the same integral. -/
theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_03Rule021BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.3 #10: splitting into two integrals. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
