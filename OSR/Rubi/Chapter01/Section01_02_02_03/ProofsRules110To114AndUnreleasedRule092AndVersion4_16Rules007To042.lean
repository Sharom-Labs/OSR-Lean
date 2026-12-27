module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SampleValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9034
  description := "rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#8"

/-- rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9067
  description := "rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#7"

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
set_option maxHeartbeats 1800000 in
end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2 - env "b" * w ^ 2 * env "e" * (env "e")⁻¹) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2 - env "b" * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨fun hkq hD0 => ?_, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow, zpow_add' hz]
    ring

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

/-- 1.2.2.3 #55 fails over `ℝ` at `p = 5 / 2`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_not_holds_real : ¬rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting h
    (fun s => if s = "p" then 5 / 2 else if s = "q" then -3 else 1)
    (by real_defined [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_02_02_03Rule112QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational]
    at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #53: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #54: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #56: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule113QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #57: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule114QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.2.3 #37: splitting into two integrals. -/
theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Version4_16Rule037QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.2.3 #38: splitting into two integrals. -/
theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Version4_16Rule038QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1223r33` with the condition `e ≠ 0`. -/
def rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #33: splitting into two integrals. -/
theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1223r32` with the condition `e ≠ 0`. -/
def rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #32: splitting into two integrals. -/
theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #7: `a + b x^2 + c x^4 = (d + e x^2) (a / d + c x^2 / e)` when
`c d^2 - b d e + a e^2 = 0`. -/
theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.body
      rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.result rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨-, hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.2.2.3 #8: the same with `b = 0`. -/
theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body
      rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #92: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions
    rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result
      rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Toolkit.quartic_factors_pos_and_sqrt_mul_eq hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.conditions rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.body rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.result
        rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn3 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := b) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) H3 hn2
          (by linear_combination 1 * h)
  have hn4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn7 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn4)) (hn6)
  have hn8 : 2 * d * (d + e * x ^ 2) ≠ 0 := by
    rw [show 2 * d * (d + e * x ^ 2) = 2 * d * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn6)
  refine ⟨⟨⟨H8, (L.root_ne_zero H8 hn4)⟩, H8, hn7⟩, ⟨⟨⟨⟨H8, hn8⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ (H7))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (pow_ne_zero _ (H7))⟩, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H8 hn4)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X1 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction_holds_real : rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction_holds_complex : rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_03Version4_16Rule041SqrtQuarticTrinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.conditions rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.body rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.result
        rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  have hn2 : a + c * x ^ 4 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := 0) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) H2 hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => H7 (by linear_combination (d + e * x ^ 2) * h)
  have hn6 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H6 hn3)) (hn5)
  have hn7 : 2 * d * (d + e * x ^ 2) ≠ 0 := by
    rw [show 2 * d * (d + e * x ^ 2) = 2 * d * (d + e * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn5)
  refine ⟨⟨⟨H6, (L.root_ne_zero H6 hn3)⟩, H6, hn6⟩, ⟨⟨⟨⟨H6, hn7⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ (H5))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ (H5))⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X1 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction_holds_real : rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction_holds_complex : rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_03Version4_16Rule042SqrtQuarticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule032QuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule033QuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents
