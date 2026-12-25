module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To082
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules054To066OfLinearAndQuadraticPowerByReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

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

/-- integration.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.var "f")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.var "x")))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18615
  description := "RUBI 1.2.1.3 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:59" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#59"

/-- integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.var "e")) (.var "g")) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 18634
  description := "RUBI 1.2.1.3 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#61"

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

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn5_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkk]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn5_1 hn5_2 hn5_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t))) ^ (m - 1) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1)) *
        (((((env "a" * env "e") * env "g") * env "m") +
        (((((-1) * env "c") * env "d") * env "f") * ((2 * env "p") + 3))) +
        ((((((-1) * env "c") * env "e") * env "f") * ((env "m" + (2 * env "p")) + 3)) * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => (((((env "d" + (env "e" * w))) ^ (m) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            ((env "a" * env "g") + ((((-1) * env "c") * env "f") * w))) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            ((-1) * ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul ((hasDerivAt_const t ((env "a" * env "g"))).add ((hasDerivAt_const t ((((-1) * env "c") * env "f"))).mul (hasDerivAt_id' t)))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn5_3c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn5_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_3 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : k < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkk, Complex.ext_iff] at h
    have h' : ((k : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn5_1 hn5_2 hn5_3 ⊢
    tauto
  · simp only [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t))) ^ (m - 1) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1)) *
        (((((env "a" * env "e") * env "g") * env "m") +
        (((((-1) * env "c") * env "d") * env "f") * ((2 * env "p") + 3))) +
        ((((((-1) * env "c") * env "e") * env "f") * ((env "m" + (2 * env "p")) + 3)) * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => (((((env "d" + (env "e" * w))) ^ (m) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            ((env "a" * env "g") + ((((-1) * env "c") * env "f") * w))) *
            ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) +
            ((-1) * ((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul ((hasDerivAt_const t ((env "a" * env "g"))).add ((hasDerivAt_const t ((((-1) * env "c") * env "f"))).mul (hasDerivAt_id' t)))).mul (hasDerivAt_const t (((((2 * env "a") * env "c") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn5_3c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        ring

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc4
  try simp only [hep] at hc0 hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc0, hc4, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, IsDifferentiable, Expr.varList, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpm30 : (kp : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "c" * (t ^ 2))) ^ (kp + 1) = (env "a" + (env "c" * (t ^ 2))) ^ (kp) * (env "a" + (env "c" * (t ^ 2))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "d" + (env "e" * t)) ^ (km + 1) = (env "d" + (env "e" * t)) ^ (km) * (env "d" + (env "e" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "d" + (env "e" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km) = P1
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hep, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc4
  try simp only [hep] at hc0 hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc0, hc4, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.complex, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, IsDifferentiable, Expr.varList, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpm30 : (kp : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "c" * (t ^ 2))) ^ (kp + 1) = (env "a" + (env "c" * (t ^ 2))) ^ (kp) * (env "a" + (env "c" * (t ^ 2))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "d" + (env "e" * t)) ^ (km + 1) = (env "d" + (env "e" * t)) ^ (km) * (env "d" + (env "e" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "d" + (env "e" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km) = P1
    try casesm* _ ∧ _
    field_simp
    grind

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #58: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.3 #60: raising `p` by 1. -/
theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.3 #66: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.conditions
      rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.body rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.result
      rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction_holds_real : rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction_holds_complex : rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.3 #67: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions
      rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.body rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.result
      rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_real : rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_complex : rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.3 #72: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.1.3 #73: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.1.3 #74: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.1.3 #75: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #71: lowering `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn3, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 2 * p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule071LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #81: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.body
        rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.result
      rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn3 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #82: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body
        rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #57: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body
        rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (d + e * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize P.pow (d + e * t) m = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

/-- `rubi1213r62` with the condition `c ≠ 0`. -/
def rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction with
    id := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #62: lowering `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.body
        rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section

open OSR OSR.Calculus

/-- `rubi1213r63` with the condition `c ≠ 0`. -/
def rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction with
    id := rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #63: lowering `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.body
        rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate, rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, -, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #70: lowering `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.body
        rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn4, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 2 * p + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents
  .complex :=
  rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- #59: raising the exponent of the quadratic, with a linear residual factor. -/
theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (a * g) (-(c * f)) t)).const_mul ((2 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk0 -
    k0 * U * W * (a + c * t ^ 2) * c * f * (2 * p + 3) * hDi

theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #61: raising the exponent of the quadratic, keeping that of the linear factor. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨⟨ha, hc⟩, hp⟩, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_pow_add_one K (f := fun v => d + e * v) hD0 (hasDerivAt_line d e t)).mul
    (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (f * a * c * e + -(a * g * c * d)) (c * (c * d * f + a * e * g))
        t)).const_mul (-(2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp) hr)
  generalize (2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  linear_combination (-((f + g * t) * U * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction_holds_complex : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction_holds_real : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution]) (by simp)
    rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution]) (by simp)
    rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_real_integer_exponents

