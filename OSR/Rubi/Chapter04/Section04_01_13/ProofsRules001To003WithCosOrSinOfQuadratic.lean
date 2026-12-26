module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_13.Lemmas.Provenance
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_01_13Rule002CosOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9036
  description := "rubi04_01_13Rule002CosOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:2" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#2"

/-- rubi04_01_13Rule001SinOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked) -/
def rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9070
  description := "rubi04_01_13Rule001SinOfQuadraticRewriting with NeQ[Multiply[4, c], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:1" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.13 #1** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.conditions rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.body rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.result rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.Holds .real :=
  rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate.Holds .complex :=
  rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **4.1.13 #2** with `4 c ≠ 0`: when `b² = 4 a c`, `(b + 2 c x)² / (4 c) = a + b x + c x²`. -/
theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.conditions rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.body rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.result rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.integrals := by
  intro env hc t hF
  have h4c : 4 * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hdisc : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h4c' := h4c
  simp only [ne_eq, mul_eq_zero, not_or] at h4c'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact h4c' | simpa using h4c
  · exact Eventually.of_forall fun w => by simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    congr 1
    have hu : 4 * env "c" * (4 * env "c")⁻¹ = 1 := mul_inv_cancel₀ h4c
    rw [mul_inv] at hu
    linear_combination (4⁻¹ * (env "c")⁻¹) * hdisc + (env "a" + env "b" * t + env "c" * t ^ 2) * hu

theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.Holds .real :=
  rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate.Holds .complex :=
  rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0 -/
def rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I2")))
  integrals := [("I1", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9123
  description := "Complete the square in sin(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:3" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    ReductionHolds I "x" rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.conditions rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.body rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.result rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (((-1) * I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹)) * Φ "I2" w)) := by
      funext w
      simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.body = I.sin ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hsub]; ring)

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.Holds .real := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_sub Real.cos_sub

theorem rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate.Holds .complex := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_sub Complex.cos_sub

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_13Rule001SinOfQuadraticRewriting_holds_complex_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting, rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule001SinOfQuadraticRewriting_holds_real_integer_exponents : rubi04_01_13Rule001SinOfQuadraticRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting, rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule001SinOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule001SinOfQuadraticRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule002CosOfQuadraticRewriting_holds_complex_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting, rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule002CosOfQuadraticRewriting_holds_real_integer_exponents : rubi04_01_13Rule002CosOfQuadraticRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting, rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule002CosOfQuadraticRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule002CosOfQuadraticRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule003SinOfQuadraticExpansionListCopy_holds_complex_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule003SinOfQuadraticExpansionListCopy_holds_real_integer_exponents : rubi04_01_13Rule003SinOfQuadraticExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule003SinOfQuadraticExpansionListCopy, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule003SinOfQuadraticExpansionListCopyNondegenerate_holds_real_integer_exponents
