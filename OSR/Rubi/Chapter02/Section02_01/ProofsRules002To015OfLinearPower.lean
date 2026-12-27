module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[a, 0] (numerically checked) -/
def rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9040
  description := "rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[a, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:9" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#9"

/-- rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion with NeQ[a, 0] (numerically checked) -/
def rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate : CalculusRule where
  id := "integration.rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9056
  description := "rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion with NeQ[a, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:10" "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#10"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.1 #9** with `a d (m + 1) ≠ 0`, `a ≠ 0` and `m > 0`. -/
theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.conditions rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.body rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.result rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "a" * env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "m") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, Defined, eval, hkm] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_m] at hg
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e2 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, e2, Toolkit.toInt_neg_one] at hw ⊢
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    exact ⟨⟨fun h => absurd h (by omega), ⟨hW'.1.1, hW'.1.2⟩, hW'.2⟩, ha⟩
  · simp only [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hU : env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h ⊢
      first | exact h.2 | tauto
    have hEF : eval I (Function.update env "x" t) rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.body = (env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))⁻¹ := by
      simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ j * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))⁻¹) t := by
      convert hΦ using 1
      simp [eval, hkm, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.result) =
        fun w => (env "c" + env "d" * w) ^ (j + 1) * (env "a" * env "d" * (env "m" + 1))⁻¹ + -1 * env "b" * (env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hkm, e2, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    generalize eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) = G at hU hΦ'
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inr (by omega))).comp t hL
    have hWW : env "a" * env "d" * (env "m" + 1) * (env "a" * env "d" * (env "m" + 1))⁻¹ = 1 := mul_inv_cancel₀ hW
    have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
    have hui : (env "a" + env "b" * G) * (env "a" + env "b" * G)⁻¹ = 1 := mul_inv_cancel₀ hU
    refine ((hP.mul_const (env "a" * env "d" * (env "m" + 1))⁻¹).add (hΦ'.const_mul (-1 * env "b" * (env "a")⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    generalize (env "a" * env "d" * (env "m" + 1))⁻¹ = Wi at hWW ⊢
    rw [h_m] at hWW
    push_cast
    linear_combination ((env "c" + env "d" * t) ^ j * (env "a")⁻¹) * hWW + ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * G)⁻¹ - (env "c" + env "d" * t) ^ j * ((j : 𝕜) + 1) * env "d" * Wi) * hai - ((env "c" + env "d" * t) ^ j * (env "a")⁻¹) * hui

/-- **2.1 #10** with `a ≠ 0`, `p < 0` and `m > 0`. -/
theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.conditions rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.body rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.result rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate])
  have hgp := hc (.gt (.int 0) (.var "p")) (by simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [h_m] at hgm
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hq : q < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [h_p] at hgp
    have h' : I.lt ((q : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, Defined, eval, hkm, hkp, e2] at hw ⊢ <;>
      first | exact ⟨hw.1, hw.2.1, fun _ => hw.2.2 hq⟩ | exact ⟨⟨hw.1, hw.2.1⟩, hw.2.1, hw.2.2⟩
  · filter_upwards [hF] with w hw
    simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkp, e2, Toolkit.toInt_neg_one] at hw ⊢
    exact ha
  · simp only [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hU : (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, Defined, eval, hkm, hkp] at h ⊢
      first | exact h.2 hq | tauto
    have hEF : eval I (Function.update env "x" t) rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.body = (env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ q := by
      simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, eval, hkm, hkp]
    have hΦ1 : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ (q + 1)) t := by
      convert hΦ.1 using 1
      simp [eval, hkm, e2]
    have hΦ2 : HasDerivAt (Φ "I2") ((env "c" + env "d" * t) ^ j * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) * (env "a" + env "b" * eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) ^ q) t := by
      convert hΦ.2 using 1
      simp [eval, hkm, hkp]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.result) =
        fun w => 1 * (env "a")⁻¹ * Φ "I1" w + -1 * env "b" * (env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    generalize eval I (Function.update env "x" t) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) = G at hU hΦ1 hΦ2
    have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
    refine ((hΦ1.const_mul (1 * (env "a")⁻¹)).add (hΦ2.const_mul (-1 * env "b" * (env "a")⁻¹))).congr_deriv ?_
    rw [zpow_add_one₀ hU]
    linear_combination ((env "c" + env "d" * t) ^ j * (env "a" + env "b" * G) ^ q) * hai

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_real_integer_exponents : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.Holds .real :=
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.Holds .complex :=
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_real_integer_exponents : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.Holds .real :=
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_complex_integer_exponents : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.Holds .complex :=
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.conditions
      rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.body rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.result
      rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, -, ⟨⟨ha, hd⟩, hm1⟩, -⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩, hU⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun x hx =>
    K.defined_add_one hx, Or.inl ⟨⟨ha, hd⟩, hm1⟩⟩, Or.inl ha⟩, ?_⟩⟩
  have hU0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hU.self_of_nhds
  simp only [K.pow_neg_one] at hΦ ⊢
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 hΦ ⊢
  have hC0 := hC.self_of_nhds
  have hc0 : c + d * t ≠ 0 := K.ne_zero _ _ hC0
  have hP := K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0)
  refine ((hP.mul_const _).add ((hΦ.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.conditions
      rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.body rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.result
      rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, ha⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, ⟨hE1, hE2⟩, hU.mono fun x hx => K.defined_add_one hx⟩, ⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩,
    hU⟩, fun Φ h1 h2 => ⟨Or.inl ha, ?_⟩⟩
  have hU0 := K.ne_zero _ _ hU.self_of_nhds
  rw [K.pow_add_one _ hU0] at h1
  simp only [K.pow_neg_one]
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 h1 h2 ⊢
  refine ((h1.const_mul a⁻¹).add ((h2.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  field_simp
  ring

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_real : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_off_all_cuts : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_complex : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_off_all_cuts

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_real : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_off_all_cuts : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_complex : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_off_all_cuts

/-- Release 2.1 #14: rewriting as the same integral. -/
theorem rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.conditions rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.body rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.result rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "v0" = v0, env "v1" = v1 at *
  tauto

theorem rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_real : rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .real := rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_complex : rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.1 #8: rewriting as the same integral. -/
theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.conditions
      rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.body rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.result
      rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_real : rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .real :=
  rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_complex : rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 2.1 #12: rewriting as the same integral. -/
theorem rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.conditions
      rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.body rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.result
      rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_real : rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .real :=
  rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_complex : rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule015LinearPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_01Rule002LinearPowerTimesExpPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule002LinearPowerTimesExpPowerReduction.conditions rubi02_01Rule002LinearPowerTimesExpPowerReduction.body rubi02_01Rule002LinearPowerTimesExpPowerReduction.result rubi02_01Rule002LinearPowerTimesExpPowerReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_01Rule002LinearPowerTimesExpPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_01Rule002LinearPowerTimesExpPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "b" = b, env "F" = F, env "g" = g,
      env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨Hg1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := b * P.pow F (g * (e + f * x))) (e := n + -1) (r := P.pow (b
      * P.pow F (g * (e + f * x))) n * (b * P.pow F (g * (e + f * x)))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2]
  have hn1 : f * g ≠ 0 := by
    rw [show f * g = f * g by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (e * g) (f * g) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2.1) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H6))
  have hn3 : f * g * n * I.ln F ≠ 0 := by
    rw [show f * g * n * I.ln F = f * g * I.ln F * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H3)) (hn2)) (H5)
  refine ⟨⟨hp2.1, H8, H9⟩, ⟨⟨⟨⟨H7, H8, H9⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (g * (e + f * x)) ≠ 0 := (L.pow_ne H8)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow F (g * (e + f * x)) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_01Rule002LinearPowerTimesExpPowerReduction_holds_real : rubi02_01Rule002LinearPowerTimesExpPowerReduction.HoldsForAllExponents .real := rubi02_01Rule002LinearPowerTimesExpPowerReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_01Rule002LinearPowerTimesExpPowerReduction_holds_complex : rubi02_01Rule002LinearPowerTimesExpPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <| rubi02_01Rule002LinearPowerTimesExpPowerReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_01Rule003LinearPowerTimesExpPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule003LinearPowerTimesExpPowerReduction.conditions rubi02_01Rule003LinearPowerTimesExpPowerReduction.body rubi02_01Rule003LinearPowerTimesExpPowerReduction.result rubi02_01Rule003LinearPowerTimesExpPowerReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_01Rule003LinearPowerTimesExpPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_01Rule003LinearPowerTimesExpPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "b" = b, env "F" = F, env "g" = g,
      env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2) * (c + d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + d
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := b * P.pow F (g * (e + f * x))) (e := n + -1) (r := P.pow (b
      * P.pow F (g * (e + f * x))) n * (b * P.pow F (g * (e + f * x)))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : d * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * d * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  have hn3 : f * g ≠ 0 := by
    rw [show f * g = f * g by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (e * g) (f * g) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2.1) (Or.inl hn3)
  refine ⟨⟨hp1.1, H8, H9⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn2⟩, hb1, hn2⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (g * (e + f * x)) ≠ 0 := (L.pow_ne H8)
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (c + d * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow F (g * (e + f * x)) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi02_01Rule003LinearPowerTimesExpPowerReduction_holds_real : rubi02_01Rule003LinearPowerTimesExpPowerReduction.HoldsForAllExponents .real := rubi02_01Rule003LinearPowerTimesExpPowerReduction_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi02_01Rule003LinearPowerTimesExpPowerReduction_holds_complex : rubi02_01Rule003LinearPowerTimesExpPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <| rubi02_01Rule003LinearPowerTimesExpPowerReduction_holds_of_laws InterpretationLaws.complex .complex
    (.complex .none)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion_holds_complex : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate) rfl []
    (by simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion, rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate]) (by simp)
    rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion_holds_real : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate) rfl []
    (by simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansion, rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate]) (by simp)
    rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy_holds_complex : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy, rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy_holds_real : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy, rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate_holds_real.off_all_cuts_real
