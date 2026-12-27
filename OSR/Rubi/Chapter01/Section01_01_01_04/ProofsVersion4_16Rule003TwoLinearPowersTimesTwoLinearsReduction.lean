module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[b, d, Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], Add[m, 1], Add[n, 1]], 0] (numerically checked) -/
def rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)))))) (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2))) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.int 2) (.app2 .mul (.int 3) (.var "n"))) (.pow (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")) (.var "h")) (.app2 .add (.app2 .add (.int 2) (.app2 .mul (.int 3) (.var "m"))) (.pow (.var "m") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.int 6) (.pow (.var "m") (.int 2))) (.app2 .mul (.int 5) (.var "n"))) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 5))))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9063
  description := "rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction with NeQ[Multiply[b, d, Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], Add[m, 1], Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:3" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.4 #3** with `b d (b c - a d)² (m + 1)(n + 1) ≠ 0`. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hD : ((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkm : I.toInt? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have h_m : env "m" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have h_n : env "n" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have e1 : I.toInt? (env "m" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body →
      (j < 0 → ¬(env "a" + env "b" * w) = 0) ∧ (k < 0 → ¬(env "c" + env "d" * w) = 0) := by
    intro w h
    simpa [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, hkm, hkn] using h
  have hD' : ¬((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) = 0 := hD
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hkm, hkn, e1, e2]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    have g1 : j + 1 < 0 → ¬(env "a" + env "b" * w) = 0 := fun h => h1 (by omega)
    have g2 : k + 1 < 0 → ¬(env "c" + env "d" * w) = 0 := fun h => h2 (by omega)
    simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    first | exact ⟨⟨⟨hD', g1⟩, g2⟩, hD'⟩ | exact ⟨⟨⟨by simpa using hD', g1⟩, g2⟩, by simpa using hD'⟩
  · simp only [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hA, hC⟩ := hBody t hF.self_of_nhds
    have hA0 : (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hA h)
      · exact Or.inr (by omega)
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hC h)
      · exact Or.inr (by omega)
    have hA1 : (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hA0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hC1 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t) ^ (j + 1) * (env "c" + env "d" * t) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, hkm, hkn, e1, e2]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body =
        (env "a" + env "b" * t) ^ j * (env "c" + env "d" * t) ^ k * (env "e" + env "f" * t) * (env "g" + env "h" * t) := by
      simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, hkm, hkn]
    set W := (((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)))⁻¹ with hW_def
    have hWW : ((((env "b" * env "d") * ((env "b" * env "c") + (((-1) * env "a") * env "d")) ^ 2) * (env "m" + 1)) * (env "n" + 1)) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ hD
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result) =
        fun w => ((((((((env "b" ^ 2 * env "c") * env "d") * env "e") * env "g") * (env "n" + 1)) + (((((env "a" ^ 2 * env "c") * env "d") * env "f") * env "h") * (env "n" + 1))) + ((env "a" * env "b") * (((((env "d" ^ 2 * env "e") * env "g") * (env "m" + 1)) + (((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1))) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 2))))) + ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * w) * W * (env "a" + env "b" * w) ^ (j + 1) * (env "c" + env "d" * w) ^ (k + 1) +
          -1 * ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * ((2 + (3 * env "n")) + env "n" ^ 2)) + ((((env "a" * env "b") * env "d") * (env "n" + 1)) * (((((2 * env "c") * env "f") * env "h") * (env "m" + 1)) + ((((-1) * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 3))))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * ((2 + (3 * env "m")) + env "m" ^ 2)) + ((((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1)) * ((env "m" + env "n") + 3))) + (((env "d" ^ 2 * env "e") * env "g") * ((((6 + env "m" ^ 2) + (5 * env "n")) + env "n" ^ 2) + (env "m" * ((2 * env "n") + 5))))))) * W * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, hkm, hkn, e1, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hP : HasDerivAt (fun w => (((((((env "b" ^ 2 * env "c") * env "d") * env "e") * env "g") * (env "n" + 1)) + (((((env "a" ^ 2 * env "c") * env "d") * env "f") * env "h") * (env "n" + 1))) + ((env "a" * env "b") * (((((env "d" ^ 2 * env "e") * env "g") * (env "m" + 1)) + (((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1))) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 2))))) + ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * w) (((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * (env "n" + 1)) + ((((((-1) * env "a") * env "b") * env "d" ^ 2) * ((env "f" * env "g") + (env "e" * env "h"))) * (env "n" + 1))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * (env "m" + 1)) + (((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1))) + (((env "d" ^ 2 * env "e") * env "g") * ((env "m" + env "n") + 2))))) * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d" * 1) t :=
      ((hasDerivAt_id' t).const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hA1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hC1) hCd
    refine ((((hP.mul_const W).mul hAp).mul hCp).add (hΦ'.const_mul (-1 * ((((((env "a" ^ 2 * env "d" ^ 2) * env "f") * env "h") * ((2 + (3 * env "n")) + env "n" ^ 2)) + ((((env "a" * env "b") * env "d") * (env "n" + 1)) * (((((2 * env "c") * env "f") * env "h") * (env "m" + 1)) + ((((-1) * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * ((env "m" + env "n") + 3))))) + (env "b" ^ 2 * (((((env "c" ^ 2 * env "f") * env "h") * ((2 + (3 * env "m")) + env "m" ^ 2)) + ((((((-1) * env "c") * env "d") * ((env "f" * env "g") + (env "e" * env "h"))) * (env "m" + 1)) * ((env "m" + env "n") + 3))) + (((env "d" ^ 2 * env "e") * env "g") * ((((6 + env "m" ^ 2) + (5 * env "n")) + env "n" ^ 2) + (env "m" * ((2 * env "n") + 5))))))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hC0]
    generalize (env "a" + env "b" * t) ^ j = Am
    generalize (env "c" + env "d" * t) ^ k = Cn
    clear_value W
    simp only [h_m, h_n] at hWW ⊢
    push_cast
    linear_combination (Am * Cn * (env "e" + env "f" * t) * (env "g" + env "h" * t)) * hWW

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #3: raising the exponents of `a + b x` and `c + d x`. -/
theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
      rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hk⟩ := hcs
  obtain ⟨⟨⟨⟨hb, hd⟩, hs0⟩, hm⟩, hn⟩ := id hk
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨hAi, hCi⟩, fun Φ h1 => ⟨⟨⟨⟨Or.inl hk, hAi⟩, hCi⟩, Or.inl hk⟩, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).mul
    (K.hasDerivAt_affine_pow_div hAi.self_of_nhds)).mul (K.hasDerivAt_affine_pow_div hCi.self_of_nhds)).add
      (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hA0, K.pow_add_one n hC0]
  generalize P.pow (a + b * t) m = U
  generalize P.pow (c + d * t) n = V
  have hs1 : b * c + -(a * d) ≠ 0 := fun h => hs0 (by rw [h]; ring)
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
