module

public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To115AndUnreleasedRules119To120AndVersion4_16Rules011To084
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "d1"+env "e1"*z^jnon2)*(env "d2"+env "e2"*z^jnon2)=env "d1"*env "d2"+env "e1"*env "e2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "d1"+env "e1"*z^jnon2) (env "d2"+env "e2"*z^jnon2) jq
  rw [factor] at power
  have nonzero : jq<0 → env "d1"*env "d2"+env "e1"*env "e2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "q", "m", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 5380
  description := "RUBI 1.2.3.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  have hmn2 : env "mn2" = 2 * env "mn" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn"))) (by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] using hΦ

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have hmn2 : env "mn2" = -2 * env "n" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))) (by simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting] using hΦ

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-1 * env "n" * env "p") = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(env "n" * env "p")) = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -1 * env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(env "n" * env "p")) = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" - env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -1 * env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(env "n" * env "p")) = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" - env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j = (w ^ j)⁻¹ * (env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] using hΦ

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .real := rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .complex := rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.Holds .real := rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.Holds .complex := rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.Holds .real := rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.Holds .complex := rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn, hkkn2, hkkp, hkkq] at h
  have eqp : intValue? (env "q" + env "p") = some (kq + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body →
      (km < 0 → env "f" * w ≠ 0) ∧ (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧
          (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq_some_iff _ _).1 hkkn2, (intValue?_eq_some_iff _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℝ) = ((kn * 2 : ℤ) : ℝ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℝ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf0, hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" * w ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkm, hkkn, hkkp, eqp, Toolkit.intValue_real_neg_one] at hf0 hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ km * (env "d" + env "e" * t ^ kn) ^ (kq + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkm, hkkn, hkkp, eqp, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body =
        (env "f" * t) ^ km * (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, eval, FieldInterpretation.real, hkkm, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kq + kp) := by
      rw [show kq + kp = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn, hkkn2, hkkp, hkkq] at h
  have eqp : intValue? (env "q" + env "p") = some (kq + kp) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body →
      (km < 0 → env "f" * w ≠ 0) ∧ (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧
          (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq_some_iff _ _).1 hkkn2, (intValue?_eq_some_iff _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℂ) = ((kn * 2 : ℤ) : ℂ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℂ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf0, hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" * w ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkm, hkkn, hkkp, eqp,
        Toolkit.intValue_complex_neg_one] at hf0 hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ km * (env "d" + env "e" * t ^ kn) ^ (kq + kp) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkm, hkkn, hkkp, eqp, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body =
        (env "f" * t) ^ km * (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kq + kp) := by
      rw [show kq + kp = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #69: rewriting as another integral. -/
theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result
      rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, -, hi2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #18: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.conditions
      rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.body
      rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #92: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body
      rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #93: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.conditions
      rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body
      rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #100: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions
      rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body
      rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(n * k) = m + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

/-- Release #115: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "f" = f, env "m" = m, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2,
    env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have step (x : 𝕜) (hy : P.powDefined x (n * 2⁻¹)) (hu : P.powDefined
    (d1 + e1 * P.pow x (n * 2⁻¹)) q)
      (hv : P.powDefined (d2 + e2 * P.pow x (n * 2⁻¹)) q) :
      P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q ∧ P.pow (d1 * d2 + e1 * e2 * P.pow x n) q =
        P.pow (d1 + e1 * P.pow x (n * 2⁻¹)) q * P.pow (d2 + e2 * P.pow x (n * 2⁻¹)) q := by
    have h := (double_and_negative_power_values K combine hy).2.2.1
    rw [show 2 * (n * 2⁻¹) = n by field_simp] at h
    rw [h, show d1 * d2 + e1 * e2 * P.pow x (n * 2⁻¹) ^ 2 =
      (d1 + e1 * P.pow x (n * 2⁻¹)) * (d2 + e2 * P.pow x (n * 2⁻¹)) by
        linear_combination -P.pow x (n * 2⁻¹) * h0]
    by_cases hi : ∃ j : ℤ, q = j
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)),
        by simp only [K.pow_int, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? q = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact conjugate d1 e1 d2 e2 q _ (hd1.resolve_left hi') (hd2.resolve_left hi')
        (by linear_combination h0) hi hu hv
  have hW : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q := by
    filter_upwards [hY, hU, hV] with x h₁ h₂ h₃ using (step x h₁ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [(step t hY.self_of_nhds hU.self_of_nhds hV.self_of_nhds).2]
  ring

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int
    Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int
    Section01_02.complex_pow_mul_of_opposite_slopes

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _
  (List.mem_of_getElem? (i := 7) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    7) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var
    rfl) (.pow_eq_sq_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex :=
  rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    trivial rfl))) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex :=
  rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.x rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 1) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution .complex :=
  rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting, rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting, rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting, rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewriting, rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_04Version4_16Rule018XPowerTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := -2 * mn) (r := (P.pow x mn ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + mn * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x mn ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * mn) (r := (P.pow x mn)⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H13 ⊢
  have hn1 : P.pow x mn * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x mn) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x mn = (P.pow x mn * e + d) by ring, ])
  have hx1 : P.pow x mn ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x mn)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x mn)⁻¹ = ((P.pow x mn
        * e + d)) / (P.pow x mn) by (generalize P.pow x mn = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x mn ^ (-k1) = (P.pow x mn ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x mn)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1 * (P.pow x mn ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x mn)⁻¹ = (P.pow x mn * e + d)
          * P.pow x mn ^ (-1 : ℤ) by (generalize P.pow x mn = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x mn), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp5.1⟩, hp1.1, H13⟩, ?_⟩
  have hx2 : P.pow x mn ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x mn = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := rubi01_02_03_04Rule101XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, hq1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H17 ⊢
  have hn2 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hn3 : P.pow x n * c * e + b * e - c * d ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n * c
        * e + b * e - c * d) * ((P.pow x n
        * e + d) / e ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n * e + d) ^ k1 * (P.pow x n * c * e + b
      * e - c * d) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n
          * e + d) * (P.pow x n * c * e + b * e - c * d)
          * e ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * P.pow x n) ^ k1 = (P.pow x n * e + d) ^ k1 := by
    rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ]
  have hp3 := L.shift (v := d + e * P.pow x n) (e := q + (k1 : 𝕜)) (r := P.pow (d + e
      * P.pow x n) q * (P.pow x n * e + d) ^ k1) 1 k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn4 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n = ((P.pow x n * c * e + b
        * e - c * d)) / (e ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn3) (pow_ne_zero _ H5)
  have hp4 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * c * e + b * e - c * d) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n = (P.pow x n * c * e + b
          * e - c * d) * e ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp; ring),
          mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H12, H13, hp3.1⟩, ⟨H4, H5, H13⟩, hp4.1⟩, ?_⟩
  ring

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
