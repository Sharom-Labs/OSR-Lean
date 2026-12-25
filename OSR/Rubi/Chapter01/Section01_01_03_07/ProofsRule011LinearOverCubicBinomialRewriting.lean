module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules011To052
public import OSR.Toolkit.Provenance
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_01_03_07.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting with NeQ[b, 0]; NeQ[B, 0] -/
def rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "B") (.int 3)) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "A") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "B")) (.var "x"))) (.app2 .mul (.pow (.var "B") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  independent := ["a", "b", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "B") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "A") (.int 3)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 9281
  description := "rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting with NeQ[b, 0]; NeQ[B, 0]"
  provenance := Section01_01_03_07.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.conditions rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.body rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.result rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "B") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "A") (.int 3)))) (.int 0)) (by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate])
  have h3 : I.toInt? (3 : 𝕜) = some 3 := (I.toInt?_eq _ _).2 (by simp)
  simp [Condition.Holds, Defined, eval, h3] at heq
  have hb : env "b" ≠ 0 := by have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hB : env "B" ≠ 0 := by have h := hc (.ne (.var "B") (.int 0)) (by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hid : ∀ w : 𝕜, env "B" ^ 3 * (env "a" + env "b" * w ^ 3) = env "b" * (env "A" + env "B" * w) * (env "A" ^ 2 + -1 * env "A" * env "B" * w + env "B" ^ 2 * w ^ 2) := by
    intro w; linear_combination heq
  have hPne : ∀ w : 𝕜, (env "a" + env "b" * w ^ 3) ≠ 0 → (env "A" ^ 2 + -1 * env "A" * env "B" * w + env "B" ^ 2 * w ^ 2) ≠ 0 := by
    intro w h hP
    apply h
    have : env "B" ^ 3 * (env "a" + env "b" * w ^ 3) = 0 := by rw [hid w, hP, mul_zero]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h1) hB
    · exact h1
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.body → (env "a" + env "b" * w ^ 3) ≠ 0 := by
    intro w h
    simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, Defined, eval, h3, Toolkit.toInt_neg_one] at h
    first | exact h | exact h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hP := hPne w (hBody w hw)
    simp [Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    intro h; apply hP; linear_combination h
  · exact Eventually.of_forall fun w => by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, h3, Toolkit.toInt_neg_one, hb]
  · simp only [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hP0 := hPne t hQ0
    have hΦ' : HasDerivAt (Φ "I1") (1 * (env "A" ^ 2 + -1 * env "A" * env "B" * t + env "B" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.body = (env "A" + env "B" * t) * (env "a" + env "b" * t ^ 3)⁻¹ := by
      simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, eval, h3, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.result) =
        fun w => env "B" ^ 3 * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate, eval, assignmentWithIntegralValues, h3, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have k := hid t
    generalize (env "A" ^ 2 + -1 * env "A" * env "B" * t + env "B" ^ 2 * t ^ 2) = Pv at hP0 k ⊢
    generalize (env "a" + env "b" * t ^ 3) = Qv at hQ0 k ⊢
    field_simp
    first | linear_combination k | linear_combination -k | linear_combination (-1) * k

theorem rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.Holds .real := rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_complex_integer_exponents : rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate.Holds .complex := rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting_holds_complex_integer_exponents : rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting, rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate]) (by simp)
    rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting_holds_real_integer_exponents : rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_01_03_07Rule011LinearOverCubicBinomialRewriting, rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate]) (by simp)
    rubi01_01_03_07Rule011LinearOverCubicBinomialRewritingNondegenerate_holds_real_integer_exponents
