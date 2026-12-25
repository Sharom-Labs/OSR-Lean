module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To067AndVersion4_16Rules011To012
public import OSR.Toolkit.General
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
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

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 5300
  description := "RUBI 1.2.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#11"

/-- integration.rubi01_02_03_03Rule061ThreeBinomialPowersRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "g", "n", "q", "r", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 5360
  description := "RUBI 1.2.3.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:51" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#51"

/-- rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9050
  description := "rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-1 * env "n" * env "p") = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(env "n" * env "p")) = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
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
  · simp only [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting] using hΦ

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.Holds .real := rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.Holds .complex := rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq, hkkr] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kr < 0 → env "f" + env "g" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq, hkkr] at h ⊢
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
  · simp only [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hG, hQ⟩ := hD w hw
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
    simp [Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkr, epq, Toolkit.intValue_real_neg_one] at hw0 hw2 hL hG hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkp, hkkr, epq, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq * (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, -, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq, hkkr] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kr < 0 → env "f" + env "g" * w ^ kn ≠ 0) ∧ (kp < 0 → env "a" + env "c" * w ^ kn2 ≠ 0) :=
          by
    intro w h
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq, hkkr] at h ⊢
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
  · simp only [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hG, hQ⟩ := hD w hw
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
    simp [Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkr, epq,
        Toolkit.intValue_complex_neg_one] at hw0 hw2 hL hG hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkp, hkkr, epq, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq * (env "f" + env "g" * t ^ kn) ^ kr *
        (env "a" + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, -, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" * t ^ kn ≠ 0 ∧ env "a" *
        (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq] at h ⊢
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
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkn, hkkp, epq, Toolkit.intValue_real_neg_one] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkp, epq, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq] at h ⊢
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
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkn, hkkp, epq, Toolkit.intValue_complex_neg_one] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkp, epq, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.3 #12** with `d ≠ 0` and `e ≠ 0`: `a + c x²ⁿ = (d + e xⁿ) (a/d + c xⁿ/e)`. -/
theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ (2 * j)) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := fun w => by
    rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    linear_combination (-(w ^ j) * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ j) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ j) * hei - env "a" * hdi - env "c" * (w ^ j) ^ 2 * hei
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "p" + env "q") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ (2 * j)) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, hkn, hkn2, hkm, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkmp, hkp, Toolkit.toInt_neg_one, hd, he]
    refine ⟨⟨h0', fun hkq => ?_⟩, h0', fun hq h0 => h2' hq (by rw [hQ w, h0, mul_zero])⟩
    by_cases hq : q < 0
    · intro h0
      exact h2' hq (by rw [hQ w, h0, zero_mul])
    · exact h1' (by omega)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, eval, hkn, hkn2, hkm, hkp, hkmp, Toolkit.toInt_neg_one]
    have hz : (env "d" + env "e" * t ^ j) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ j) _ q, zpow_add' hz]
    ring

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.Holds .real :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.Holds .complex :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] -/
def rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q", "r", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9172
  description := "rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0]"
  provenance := Section01_02.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#50"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n] at h
  rcases hk_r : I.toInt? (env "r") with _ | kr
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have epq : I.toInt? (env "p" + env "q") = some (k + kq) := (I.toInt?_eq _ _).2 (by rw [h_p, h_q]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := by
    intro w
    field_simp
    first | linear_combination (-(w ^ j)) * heq | linear_combination (w ^ j) * heq | linear_combination (-(w ^ j) * env "d" * env "e") * heq | linear_combination (w ^ j * env "d" * env "e") * heq
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (kr < 0 → (env "f" + env "g" * w ^ j) ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p, e2, hsq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hD : k + kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0 := by
      intro h
      by_cases hq : kq < 0
      · exact h2 hq
      · have := h4 (by omega); rw [hQ w] at this; exact left_ne_zero_of_mul this
    have hE : k < 0 → (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) ≠ 0 := by
      intro h; have := h4 h; rw [hQ w] at this; exact right_ne_zero_of_mul this
    simp [Defined, eval, hk_n, hk_r, hk_p, epq, Toolkit.toInt_neg_one, hd, he]
    exact ⟨⟨⟨h1, hD⟩, h1, h3⟩, h1, hE⟩
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined]
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := hBody t hF.self_of_nhds
    have hadd : (env "d" + env "e" * t ^ j) ^ (k + kq) = (env "d" + env "e" * t ^ j) ^ k * (env "d" + env "e" * t ^ j) ^ kq := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hkq : 0 ≤ kq := by by_contra h; exact h2 (by omega) hD0
        have hk' : 0 ≤ k := by
          by_contra h
          have := h4 (by omega); rw [hQ t, hD0, zero_mul] at this; exact this rfl
        rcases em (k + kq = 0) with h0 | h0
        · have : k = 0 := by omega
          have : kq = 0 := by omega
          subst_vars; simp
        · exact zpow_add' (Or.inr (Or.inl h0))
      · exact zpow_add₀ hD0 _ _
    have key : (env "d" + env "e" * t ^ j) ^ (k + kq) * (env "f" + env "g" * t ^ j) ^ kr * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ j) ^ k = (env "d" + env "e" * t ^ j) ^ kq * (env "f" + env "g" * t ^ j) ^ kr * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ k := by
      rw [hQ t, mul_zpow, hadd]
      ring
    simpa [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, eval, hk_q, hk_n, hk_r, hk_p, e2, epq, hsq, Toolkit.toInt_neg_one] using key

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.Holds .real := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.Holds .complex := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, he, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #12: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`. -/
theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.conditions
      rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.body
      rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #50: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, with a third factor. -/
theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #51: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`, with a third factor.
  -/
theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.conditions
      rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.body
      rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.result rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #47: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.conditions
      rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body
      rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(n * k) = ((0 : ℤ) : 𝕜) + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

/-- Release #64: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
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

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int
    Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int
    Section01_02.complex_pow_mul_of_opposite_slopes

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewriting, rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule012TwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule061ThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule061ThreeBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewriting, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule061ThreeBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule061ThreeBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewriting, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule061ThreeBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule061ThreeBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewriting, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule061ThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule061ThreeBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule061ThreeBinomialPowersRewriting, rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule061ThreeBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

