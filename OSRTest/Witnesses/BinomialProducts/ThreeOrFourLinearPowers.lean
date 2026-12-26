module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To050AndVersion4_16Rules001To042
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, sections 1.1.1.3 and 1.1.1.4): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9005
  description := "rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#38"

/-- rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked) -/
def _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9107
  description := "rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion with NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#12"

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #12** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, toInt_neg_one] at h
    refine ⟨?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, assignmentWithIntegralValues, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.body =
        (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, eval, hkp, toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy, eval, assignmentWithIntegralValues, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination (Y * U * V * (env "e" + env "f" * t)) * hu - (Y * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      (Y * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds_real_integer_exponents : Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.Holds .real :=
  Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds_complex_integer_exponents : Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy.Holds .complex :=
  Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.1.1.4 #38** with `p > 0`: `(b e - a f) (c + d x) - (d e - c f) (a + b x) = (b c - a d) (e + f x)`. -/
theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | qg
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, hkq] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body →
      (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ (qg < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, hkp, hkq, toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hA0, hC0, hG0⟩ := hD w hw
      simp [Defined, eval, e3, e4, e5, hkq, toInt_neg_one, hA0, hC0]
      first | done | exact ⟨fun h => absurd h (by omega), hG0⟩ | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, Defined, eval, assignmentWithIntegralValues, toInt_neg_one]
      first | done | exact hW | tauto | simp_all
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ (k - 1) * (env "g" + env "h" * t) ^ qg * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e3, e4, e5, hkq, toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.body =
        (env "e" + env "f" * t) ^ k * (env "g" + env "h" * t) ^ qg * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, eval, hkp, hkq, toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.integrals.map (·.1)) Φ "x" w) Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.result) =
        fun w => (env "b" * env "e" + -1 * env "a" * env "f") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w + (-1 * (env "d" * env "e" + -1 * env "c" * env "f")) * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy, eval, assignmentWithIntegralValues, toInt_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYE : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYE, mul_inv]
    have hU : (env "a" + env "b" * t) * (env "a" + env "b" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.1
    have hV : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ ht.2.1
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "e" + env "f" * t) ^ (k - 1) = Y
    generalize (env "g" + env "h" * t) ^ qg = Z
    generalize (env "a" + env "b" * t)⁻¹ = U at hU ⊢
    generalize (env "c" + env "d" * t)⁻¹ = V at hV ⊢
    generalize (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ = u at hu ⊢
    linear_combination ((Y * Z) * U * V * (env "e" + env "f" * t)) * hu - ((Y * Z) * (env "b" * env "e" + -1 * env "a" * env "f") * u * U) * hV +
      ((Y * Z) * (env "d" * env "e" + -1 * env "c" * env "f") * u * V) * hU

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds_real_integer_exponents : Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.Holds .real :=
  Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds_complex_integer_exponents : Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy.Holds .complex :=
  Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionNondegenerateCopy_holds FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.conditions Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.body Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.result Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "g" ∨ s = "h" ∨ s = "p" ∨ s = "q" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_01_04Version4_16Rule038TwoLinearPowersOverTwoLinearsExpansionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

end

end OSR.Toolkit
