module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules005To008WithPowersOfLinear
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[Power[b, 2], Power[d, 2], Add[m, n, 2], Add[m, n, 3]], 0] (numerically checked) -/
def rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)]
  priority := 9031
  description := "rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[Power[b, 2], Power[d, 2], Add[m, n, 2], Add[m, n, 3]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.4 #6** (two linear factors times powers) with `b² d² (m + n + 2)(m + n + 3) ≠ 0`. -/
theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hD : env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_n : env "n" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have e1 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body →
      (j < 0 → ¬env "a" + env "b" * w = 0) ∧ (k < 0 → ¬env "c" + env "d" * w = 0) := by
    intro w h
    simpa [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] using h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, hkm, hkn] using hBody w hw
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, by simpa [Toolkit.toInt_two] using hD⟩
  · simp only [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hA, hC⟩ := hBody t hF.self_of_nhds
    have hA0 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hA h)
      · exact Or.inr (by omega)
    have hC0 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hC h)
      · exact Or.inr (by omega)
    have hA1 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hA0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hC1 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body =
        (env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k * (env "e" + env "f" * t) * (env "g" + env "h" * t) := by
      simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, hkm, hkn]
    set W := (env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))⁻¹ with hW_def
    have hWW : env "b" ^ 2 * env "d" ^ 2 * (env "m" + env "n" + 2) * (env "m" + env "n" + 3) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ hD
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result) =
        fun w => ((-1 * (env "a" * env "d" * env "f" * env "h" * (env "n" + 2) + env "b" * env "c" * env "f" * env "h" * (env "m" + 2) + -1 * env "b" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3))) + (env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * w) * (env "a" + env "b" * w) ^ (j + 1) * (env "c" + env "d" * w) ^ (k + 1) * W +
          (env "a" ^ 2 * env "d" ^ 2 * env "f" * env "h" * (env "n" + 1) * (env "n" + 2) + env "a" * env "b" * env "d" * (env "n" + 1) * (2 * env "c" * env "f" * env "h" * (env "m" + 1) + -1 * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3)) + env "b" ^ 2 * (env "c" ^ 2 * env "f" * env "h" * (env "m" + 1) * (env "m" + 2) + -1 * env "c" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + 1) * (env "m" + env "n" + 3) + env "d" ^ 2 * env "e" * env "g" * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hP : HasDerivAt (fun w => (-1 * (env "a" * env "d" * env "f" * env "h" * (env "n" + 2) + env "b" * env "c" * env "f" * env "h" * (env "m" + 2) + -1 * env "b" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3))) + (env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * w) ((env "b" * env "d" * env "f" * env "h" * (env "m" + env "n" + 2)) * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hA1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hC1) hCd
    refine ((((hP.mul hAp).mul hCp).mul_const W).add (hΦ'.const_mul ((env "a" ^ 2 * env "d" ^ 2 * env "f" * env "h" * (env "n" + 1) * (env "n" + 2) + env "a" * env "b" * env "d" * (env "n" + 1) * (2 * env "c" * env "f" * env "h" * (env "m" + 1) + -1 * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + env "n" + 3)) + env "b" ^ 2 * (env "c" ^ 2 * env "f" * env "h" * (env "m" + 1) * (env "m" + 2) + -1 * env "c" * env "d" * (env "f" * env "g" + env "e" * env "h") * (env "m" + 1) * (env "m" + env "n" + 3) + env "d" ^ 2 * env "e" * env "g" * (env "m" + env "n" + 2) * (env "m" + env "n" + 3))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hC0]
    generalize (env "a" + env "b" * t) ^ j = Am
    generalize (env "c" + env "d" * t) ^ k = Cn
    clear_value W
    simp only [h_m, h_n] at hWW ⊢
    push_cast
    linear_combination (Am * Cn * (env "e" + env "f" * t) * (env "g" + env "h" * t)) * hWW

theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #7: rewriting as the same integral. -/
theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.conditions
      rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.body rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.result
      rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_real : rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_complex : rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) = (-1) * (m + 1)
        * (m + n + 3) * d * b ^ 2 * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H2)) (H5)) (pow_ne_zero _ H3)) (hn2)
  refine ⟨⟨hp1.1, H12⟩, ⟨⟨⟨hn3, hp1.1⟩, hp2.1⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + n + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Version4_16Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
