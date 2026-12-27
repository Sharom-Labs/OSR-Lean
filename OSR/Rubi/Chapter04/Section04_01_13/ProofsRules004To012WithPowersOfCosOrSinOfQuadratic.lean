module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_13.Lemmas.Provenance
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.13 #11 when 2 c ≠ 0 -/
def rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7020
  description := "RUBI 4.1.13 #11 when 2 c ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:11" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#11"

/-- RUBI 4.1.13 #12 when 2 c ≠ 0 -/
def rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7030
  description := "RUBI 4.1.13 #12 when 2 c ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:12" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.13 #11** with `2 c ≠ 0`. -/
theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.conditions rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.body
      rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result =
      -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.result) =
        fun w => -1 * env "e" * I.cos (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hcd _).comp t hq).const_mul (-1 * env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * I.sin (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.sin (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.Holds .real :=
  rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_cos

theorem rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate.Holds .complex :=
  rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_cos

/-- **4.1.13 #12** with `2 c ≠ 0`. -/
theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.conditions rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.body
      rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : 2 * env "c" * env "d" + -1 * env "b" * env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0))
      (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result =
      env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ := by
    intro w
    simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * I.sin (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ from funext hE]
    have hq : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((hs _).comp t hq).const_mul (env "e")).mul_const _).congr_deriv ?_
    have hB : eval I (Function.update env "x" t) rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * I.cos (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate, eval, Toolkit.toInt_two]
    rw [hB, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    generalize I.cos (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination (-S) * heq

theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.Holds .real :=
  rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin

theorem rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate.Holds .complex :=
  rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0 -/
def rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I1")) (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.var "I2")))
  integrals := [("I1", .app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))), ("I2", .app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 9124
  description := "Complete the square in cos(a + b x + c x^2), when 4 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:4" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜]
    (hsub : ∀ u v : 𝕜, I.sin (u - v) = I.sin u * I.cos v - I.cos u * I.sin v)
    (hcsub : ∀ u v : 𝕜, I.cos (u - v) = I.cos u * I.cos v + I.sin u * I.sin v) :
    ReductionHolds I "x" rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.conditions rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.body rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.result rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.result) =
        fun w => ((I.cos ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I1" w) + (I.sin ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have e1 : eval I (Function.update env "x" t) (.app1 .cos (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.cos ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e2 : eval I (Function.update env "x" t) (.app1 .sin (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) = I.sin ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) := by simp [eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have e3 : eval I (Function.update env "x" t) rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.body = I.cos ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) := by simp [rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hq : ((env "a" + (env "b" * t)) + (env "c" * t ^ 2)) = ((env "b" + ((2 * env "c") * t)) ^ 2 * (4 * env "c")⁻¹) - ((env "b" ^ 2 + ((((-1) * 4) * env "a") * env "c")) * (4 * env "c")⁻¹) := by field_simp; ring
    first | (rw [e1, e2, e3, hq, hcsub]; ring)

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.Holds .real := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.sin_sub Real.cos_sub

theorem rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate.Holds .complex := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.sin_sub Complex.cos_sub

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule007PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule008PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated_holds_real : rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated_holds_complex : rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_13Rule004CosOfQuadraticExpansion_holds_complex_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule004CosOfQuadraticExpansion_holds_real_integer_exponents : rubi04_01_13Rule004CosOfQuadraticExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule004CosOfQuadraticExpansion, Toolkit.discriminantOfQuadraticABC, Toolkit.sumExpression, Toolkit.squareExpression, Toolkit.variableExpression, Toolkit.productExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule004CosOfQuadraticExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm_holds_complex_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm, rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm_holds_real_integer_exponents : rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm, rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule011LinearTimesSinOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm_holds_complex_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm, rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm_holds_real_integer_exponents : rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm, rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule012LinearTimesCosOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents
