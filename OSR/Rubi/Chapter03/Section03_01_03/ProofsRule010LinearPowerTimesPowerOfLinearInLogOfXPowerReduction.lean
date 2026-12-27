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

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "q")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9017
  description := "rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:7" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.3 #7** with `b n (p + 1) ≠ 0`, `p < -1` and `q > 0`, over ℝ: integration by parts,
the terms in `(a + b log (c xⁿ))^(p+1)` cancel and `x (n/x) = n`. -/
theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hkn] at h
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hi : i < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
    rw [hp] at hgp; exact_mod_cast hgp
  have hl : 0 < l := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "q" + -1 * 1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e1' : intValue? (env "q" + -1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e2 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ env "a" + env "b" * Real.log (env "c" * w ^ j) ≠ 0 := by
    intro w h
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hkn] at h
    first | exact ⟨h.2.1, h.2.2 (by omega)⟩ | exact ⟨⟨h.2.1.1, h.2.1.2⟩, h.2.2 (by omega)⟩
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkq, hkn, e1, e1', e2]
      first
        | exact ⟨fun h => absurd h (by omega), h1, fun _ => h2⟩
        | exact ⟨fun h => absurd h (by omega), h1.1, h1.2, fun _ => h2⟩
        | exact ⟨fun h => absurd h (by omega), ⟨h1, fun _ => h2⟩⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkq, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), h1, fun _ => h2⟩, hW'⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), h1, fun _ => h2⟩, hW'⟩, hW'⟩
  · simp only [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨⟨-, hc0⟩, hL0⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (l - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkq, hkn, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body =
        (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i := by
      simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkq, hkp, hkn]
    set u := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu_def
    have hU : env "b" * env "n" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => w * (env "d" + env "e" * w) ^ l * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (i + 1) * u +
          env "d" * env "q" * u * Φ "I1" w + -1 * (env "q" + 1) * u * Φ "I2" w := by
      funext w
      simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkq, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hlin : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow l _ (Or.inr hl.le)) hlin
    have hLd := (hasDerivAt_zpow (i + 1) _ (Or.inl hL0)).comp t hd1
    refine (((((hasDerivAt_id' t).mul hDd).mul hLd).mul_const u).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply, id]
    have hZ : (env "d" + env "e" * t) ^ l = (env "d" + env "e" * t) ^ (l - 1) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hZ, Toolkit.zpow_add_one_of _ _ (Or.inl hL0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "d" + env "e" * t) ^ (l - 1) = Z
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i = Y
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hq, hp, hn] at hU ⊢
    push_cast
    linear_combination (Z * (env "d" + env "e" * t) * Y) * hU + (Z * (env "d" + env "e" * t) * Y * ((i : ℝ) + 1) * env "b" * u) * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.3 #7: splitting into two integrals. -/
theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hl1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (q + (-1)) = P.pow (d + e * t) q / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + (-1)) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
