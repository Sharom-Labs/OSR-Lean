module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRules001To010AndVersion4_16Rules001To008
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.Algebraic
import OSR.Toolkit.HalfPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_03_01Rule005TrinomialPowerReduction with NeQ[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9115
  description := "rubi01_02_03_01Rule005TrinomialPowerReduction with NeQ[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m#5"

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.conditions rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.body rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.result
      rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting])
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hn2 : env "n2" = 2 * env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have k1 : I.toInt? (2 * env "n" * env "p") = some (2 * n * p) := T _ _ (by rw [hn, hp]; push_cast; ring)
  have k2 : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  have k3 : I.toInt? (-(2 * env "n")) = some (-(2 * n)) := T _ _ (by rw [hn]; push_cast; ring)
  have k4 : I.toInt? (2 * env "n") = some (2 * n) := T _ _ (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n + env "c" * w ^ (2 * n) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, Defined, eval, hkn, hkp, hn2, k4] at h
    exact ⟨h.1.1 hneg, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, k1, k2, k3, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw0
    rw [show w ^ (2 * n) = w ^ n * w ^ n by rw [two_mul, zpow_add₀ hw0]] at h0 ⊢
    field_simp at h0
    linear_combination h0
  · exact Eventually.of_forall fun _ => by simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, Defined]
  · simp only [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting, eval, k1, k2, k3, k4, hkn, hkp, hn2]
    simpa [zpow_neg] using Toolkit.zpow_mul_trinomial_neg_zpow_eq t (env "a") (env "b") (env "c") n p ht0

theorem rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.Holds .real :=
  rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting.Holds .complex :=
  rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.1 #5** with `a n (p + 1) (b² - 4 a c) ≠ 0` and `p < -1`: the reduction of
`(a + b xⁿ + c x²ⁿ)^p`. -/
theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.conditions rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.body rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.result rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate])
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, Defined, eval, hkn, hkp] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e1' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.body →
      ((j < 0 → ¬w = 0) ∧ (2 * j < 0 → ¬w = 0)) ∧ (q < 0 → ¬(env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) = 0) := by
    intro w h
    simpa [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, Defined, eval, hkn, hkp, e1, Toolkit.toInt_two] using h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD w hw
    simp [Defined, eval, hkn, e1', e2, Toolkit.toInt_two]
    first | exact ⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩ | exact ⟨h1, ⟨h1, h2⟩, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD w hw
    simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨⟨h1, ⟨h1, h2⟩, fun h => h3 (by omega)⟩, hW'.1, by simpa using hW'.2⟩
  · simp only [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hj1, hj2⟩, hA⟩ := hD t hF.self_of_nhds
    have hA0 : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 := hA (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") + env "b" * env "c" * (env "n" * (2 * env "p" + 3) + 1) * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkn, e1', e2, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.body = (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q := by
      simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, eval, hkn, hkp, e1, Toolkit.toInt_two]
    set u := (env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : env "a" * env "n" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.result) =
        fun w => -1 * w * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * w ^ j) * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) * u + u * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkn, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj1 h)
      · exact Or.inr (by omega)
    have hx2 : t ≠ 0 ∨ 0 ≤ 2 * j := by
      by_cases h : 2 * j < 0
      · exact Or.inl (hj2 h)
      · exact Or.inr (by omega)
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (hj1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have k2 : ((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1) * t = ((2 * j : ℤ) : 𝕜) * t ^ (2 * j) := by
      rcases em (2 * j = 0) with h0 | h0
      · rw [h0]; simp
      · have h' : t ≠ 0 ∨ 0 ≤ 2 * j - 1 := by
          by_cases h : 2 * j < 0
          · exact Or.inl (hj2 h)
          · exact Or.inr (by omega)
        rw [show t ^ (2 * j) = t ^ (2 * j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hT := hasDerivAt_zpow j t hx
    have hT2 := hasDerivAt_zpow (2 * j) t hx2
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j))) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * (((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1))) t :=
      ((hT.const_mul (env "b")).const_add (env "a")).add (hT2.const_mul (env "c"))
    have hN : HasDerivAt (fun w => -1 * w * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * w ^ j))
        (-1 * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * t ^ j) + -1 * t * (env "b" * env "c" * ((j : 𝕜) * t ^ (j - 1)))) t := by
      have := ((hasDerivAt_id' t).const_mul (-1)).mul ((hT.const_mul (env "b" * env "c")).const_add (env "b" ^ 2 + -1 * 2 * env "a" * env "c"))
      convert this using 1 <;> first | ring1 | (funext w; simp only [id]) | (funext w; ring1)
    have hAp := (hasDerivAt_zpow (q + 1) _ (Or.inl hA0)).comp t hAd
    refine (((hN.mul hAp).mul_const u).add (hΦ'.const_mul u)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hA0)]
    rw [show t ^ (2 * j) = (t ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast] at k2 ⊢
    generalize (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q = Y
    generalize t ^ (j - 1) = R1 at k1 ⊢
    generalize t ^ (2 * j - 1) = R2 at k2 ⊢
    generalize t ^ j = T at k1 k2 ⊢
    clear_value u
    simp only [h_n, h_p] at hU ⊢
    push_cast at k2 ⊢
    linear_combination Y * hU +
      (u * Y * (-(env "b" * env "c" * (env "a" + env "b" * T + env "c" * T ^ 2)) - ((q : 𝕜) + 1) * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * T) * env "b")) * k1 +
      (u * Y * (-((q : 𝕜) + 1) * ((env "b" ^ 2 + -1 * 2 * env "a" * env "c") + env "b" * env "c" * T) * env "c")) * k2

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.Holds .real :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi01_02_03_01Rule005TrinomialPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.1 #5: raising the exponent of the trinomial. -/
theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.body
      rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.result rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨ha, hn⟩, hp⟩ := id hk
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, fun Φ h1 => ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨hk, hD⟩⟩, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).mul (((K.hasDerivAt_pow_div hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_01Rule003TrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_01Rule003TrinomialPowerSubstitution.x rubi01_02_03_01Rule003TrinomialPowerSubstitution.conditions rubi01_02_03_01Rule003TrinomialPowerSubstitution.body rubi01_02_03_01Rule003TrinomialPowerSubstitution.result
      rubi01_02_03_01Rule003TrinomialPowerSubstitution.integrals rubi01_02_03_01Rule003TrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n2" (by decide) hd; ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.app2 _ (.var rfl)
    (.variable_pow_two_mul_of_reciprocal_substitution R (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))⟩

theorem rubi01_02_03_01Rule003TrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_01Rule003TrinomialPowerSubstitution .real :=
  rubi01_02_03_01Rule003TrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_02_03_01Rule003TrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_01Rule003TrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_01Rule003TrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.x rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.conditions rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.body rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.result
      rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.integrals rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _
    (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show
    rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide)

theorem rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution .real :=
  rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_01Rule009PowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_01Rule001TrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_01Rule001TrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting) rfl []
    (by simp [rubi01_02_03_01Rule001TrinomialPowerRewriting, rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting]) (by simp)
    rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_01Rule001TrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_01Rule001TrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting) rfl []
    (by simp [rubi01_02_03_01Rule001TrinomialPowerRewriting, rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting]) (by simp)
    rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_01Rule005TrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_03_01Rule005TrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction, rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_01Rule005TrinomialPowerReduction_holds_complex : rubi01_02_03_01Rule005TrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction, rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_01Rule005TrinomialPowerReduction_holds_real : rubi01_02_03_01Rule005TrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction, rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_01Rule005TrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_01Rule005TrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction, rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_01Rule005TrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_01Rule004TrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule004TrinomialPowerRewriting.conditions rubi01_02_03_01Rule004TrinomialPowerRewriting.body rubi01_02_03_01Rule004TrinomialPowerRewriting.result rubi01_02_03_01Rule004TrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule004TrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  exact ⟨⟨⟨H6, H7⟩, H8⟩, rfl⟩

theorem rubi01_02_03_01Rule004TrinomialPowerRewriting_holds_real : rubi01_02_03_01Rule004TrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_01Rule004TrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Rule004TrinomialPowerRewriting_holds_complex : rubi01_02_03_01Rule004TrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_01Rule004TrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.conditions rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.body rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.result rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule010PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ k1)⁻¹) (-k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H7 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H5)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), h, zero_mul])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp5.1⟩, hp3.1, inv_ne_zero ((zpow_ne_zero k1 (L.pow_ne H5)))⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * b + X1 * a + c) ^ k1 = X3 at *
  field_simp

theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewriting_holds_real : rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_03_01Rule010PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_01Rule010PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_01Rule010PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.conditions rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.body rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.result rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ k1)⁻¹) (-k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H7 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H5)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), h, zero_mul])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp5.1⟩, hp3.1, inv_ne_zero ((zpow_ne_zero k1 (L.pow_ne H5)))⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * b + X1 * a + c) ^ k1 = X3 at *
  field_simp

theorem rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting_holds_real : rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.1 #12, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202690
  description := "RUBI 1.2.3.1 #12"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m#12"

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.body rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.result rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H8 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2)
        * (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨⟨(L.rootDefined_of_nonneg _ Hg1), H6⟩, hn4⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H6⟩, hn6⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_01Rule007OneOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule006OneOverTrinomialExpansion.conditions rubi01_02_03_01Rule006OneOverTrinomialExpansion.body rubi01_02_03_01Rule006OneOverTrinomialExpansion.result rubi01_02_03_01Rule006OneOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule006OneOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn, ⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx hn
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_real : rubi01_02_03_01Rule006OneOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_of_laws InterpretationLaws.real
    root_defined_of_pow_defined_of_not_int_real

theorem rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_off_all_cuts : rubi01_02_03_01Rule006OneOverTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex
    root_defined_of_pow_defined_of_not_int_complex

end

end OSR.Rubi
