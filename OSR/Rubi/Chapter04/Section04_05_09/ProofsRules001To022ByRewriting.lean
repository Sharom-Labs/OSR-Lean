module

public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.RubiProvenance
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules001To022
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_09Rule001PowerOfTrinomialInSecRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12694
  description := "RUBI 4.5.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:1" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#1"

/-- integration.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 12602
  description := "RUBI 4.5.9 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:11" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#11"

/-- integration.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13505
  description := "RUBI 4.5.9 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:12" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#12"

/-- integration.rubi04_05_09Rule002PowerOfTrinomialInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13604
  description := "RUBI 4.5.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:2" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#2"

/-- integration.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13751
  description := "RUBI 4.5.9 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:5" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#5"

/-- integration.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13556
  description := "RUBI 4.5.9 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:6" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.conditions rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.body
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.result rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → (Real.cos (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (l < 0 → env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp, RealFunctions.sec] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
            ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p, RealFunctions.sec, hxw] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.body =
        (env "a" + env "b" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
        ((Real.cos (env "d" + env "e" * t))⁻¹) ^ j) ^ l := by
      simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp, RealFunctions.sec]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.cos (env "d" + env "e" * t))⁻¹) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.conditions rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.body
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.result rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → (Real.sin (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (l < 0 → env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp, RealFunctions.csc] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
            ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p, RealFunctions.csc, hxw] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.body =
        (env "a" + env "b" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
        ((Real.sin (env "d" + env "e" * t))⁻¹) ^ j) ^ l := by
      simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.sin (env "d" + env "e" * t))⁻¹) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.conditions rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body
    rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.result rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.sec] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w))⁻¹) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w))⁻¹ ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, RealFunctions.sec, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * (Real.cos (env "d" + env "e" * t))⁻¹) *
            (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t))⁻¹) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body =
        (env "A" + env "B" * (Real.cos (env "d" + env "e" * t))⁻¹) *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * t))⁻¹ ^ 2) ^ l := by
      simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.sec]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t))⁻¹) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * t))⁻¹ ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.conditions rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body
    rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.result rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w))⁻¹) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w))⁻¹ ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, RealFunctions.csc, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * (Real.sin (env "d" + env "e" * t))⁻¹) *
            (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t))⁻¹) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body =
        (env "A" + env "B" * (Real.sin (env "d" + env "e" * t))⁻¹) *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * t))⁻¹ ^ 2) ^ l := by
      simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t))⁻¹) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * t))⁻¹ ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.conditions rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.body
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.result rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧ (mm < 0 → (Real.cos (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (k < 0 → (Real.cos (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (l < 0 → env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp, RealFunctions.sec] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * ((Real.cos (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
            ((Real.cos (env "d" + env "e" * w))⁻¹) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, RealFunctions.sec, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        (((Real.cos (env "d" + env "e" * t))⁻¹) ^ mm *
            (env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.body =
        ((Real.cos (env "d" + env "e" * t))⁻¹) ^ mm *
            (env "a" + env "b" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.cos (env "d" + env "e" * t))⁻¹) ^ j) ^ l := by
      simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp, RealFunctions.sec]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * ((Real.cos (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.cos (env "d" + env "e" * t))⁻¹) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.conditions rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.body
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.result rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ (mm < 0 → (Real.sin (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (k < 0 → (Real.sin (env "d" + env "e" * w))⁻¹ ≠ 0) ∧
          (l < 0 → env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp, RealFunctions.csc] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
          ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * ((Real.sin (env "d" + env "e" * w))⁻¹) ^ k + env "c" *
            ((Real.sin (env "d" + env "e" * w))⁻¹) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, RealFunctions.csc, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        (((Real.sin (env "d" + env "e" * t))⁻¹) ^ mm *
            (env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.body =
        ((Real.sin (env "d" + env "e" * t))⁻¹) ^ mm *
            (env "a" + env "b" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.sin (env "d" + env "e" * t))⁻¹) ^ j) ^ l := by
      simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * ((Real.sin (env "d" + env "e" * t))⁻¹) ^ k + env "c" *
            ((Real.sin (env "d" + env "e" * t))⁻¹) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_05_09Rule001PowerOfTrinomialInSecRewriting
  _root_.OSR.Rubi.rubi04_05_09Rule002PowerOfTrinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_05_09.real_pow_two_mul (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u (2 * p) = PowerExtension.real.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  rcases h with h | ⟨h, k, rfl⟩
  · rw [two_mul, Real.rpow_add h, pow_two]
  · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, two_mul, zpow_add₀ h, pow_two]

theorem Section04_05_09.complex_pow_two_mul (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u (2 * p) = PowerExtension.complex.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  exact_mod_cast Complex.cpow_nat_mul u 2 p

/-- 4.5.9 #1: rewriting as another integral. -/
theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.conditions
      rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.body
      rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.result rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) n +
      c * P.pow (I.fn .sec (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .sec (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .sec (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_real : rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_09.real_pow_two_mul

theorem rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_complex : rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_09.complex_pow_two_mul

/-- 4.5.9 #2: rewriting as another integral. -/
theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.conditions
      rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.body
      rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.result rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) n +
      c * P.pow (I.fn .csc (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .csc (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .csc (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_real : rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_09.real_pow_two_mul

theorem rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_complex : rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_09.complex_pow_two_mul

/-- 4.5.9 #5: rewriting as another integral. -/
theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.conditions
      rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.body
      rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.result rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .sec (d + e * x)) n +
      c * P.pow (I.fn .sec (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .sec (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .sec (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_real : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_09.real_pow_two_mul

theorem rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_complex : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_09.complex_pow_two_mul

/-- 4.5.9 #6: rewriting as another integral. -/
theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.conditions
      rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.body
      rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.result rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .csc (d + e * x)) n +
      c * P.pow (I.fn .csc (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .csc (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .csc (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_real : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_09.real_pow_two_mul

theorem rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_complex : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_09.complex_pow_two_mul

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_09Rule001PowerOfTrinomialInSecRewriting_holds_complex : rubi04_05_09Rule001PowerOfTrinomialInSecRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting, rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_09Rule001PowerOfTrinomialInSecRewriting_holds_real : rubi04_05_09Rule001PowerOfTrinomialInSecRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting, rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_09Rule001PowerOfTrinomialInSecRewriting_holds_real_integer_exponents : rubi04_05_09Rule001PowerOfTrinomialInSecRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting, rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule001PowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule001PowerOfTrinomialInSecRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_real_integer_exponents : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting, rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_real_integer_exponents : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting, rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule002PowerOfTrinomialInCscRewriting_holds_complex : rubi04_05_09Rule002PowerOfTrinomialInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting, rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_09Rule002PowerOfTrinomialInCscRewriting_holds_real : rubi04_05_09Rule002PowerOfTrinomialInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting, rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_09Rule002PowerOfTrinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_09Rule002PowerOfTrinomialInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting, rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule002PowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule002PowerOfTrinomialInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting_holds_complex : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting, rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting_holds_real : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting, rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting_holds_real_integer_exponents : rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting, rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule011SecPowerTimesPowerOfTrinomialInSecRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting_holds_complex : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting, rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting_holds_real : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting, rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting_holds_real_integer_exponents : rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting, rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule012CscPowerTimesPowerOfTrinomialInCscRewritingNondegenerate_holds_real_integer_exponents
