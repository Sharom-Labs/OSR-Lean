module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01.StatedRules001To010
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem Section07_03_01.p_eq_pos_int_of_arctanh_power_parts_conditions (env : String → ℝ) (g : ∀ c ∈ rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions[0]! ∈ rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions by simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction])
  have gp := g _ (show rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions[1]! ∈ rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions by simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction])
  norm_num [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_real_integer_exponents : rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.body rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.result rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := Section07_03_01.p_eq_pos_int_of_arctanh_power_parts_conditions env guards
  have hP := (intValue?_eq_some_iff _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have lo : -1 < env "c"*t^n := by tauto
      have hi : env "c"*t^n < 1 := by tauto
      intro eq
      nlinarith [mul_pos (by linarith : 0<1+env "c"*t^n) (by linarith : 0<1-env "c"*t^n)]
    ·
      have dd := (Toolkit.hasDerivAt_artanh_of_mem (x := env "c"*t^n) (by tauto) (by tauto)).comp t (Toolkit.hasDerivAt_const_mul_zpow n dn)
      apply dd.congr_deriv
      ring
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm,h2,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.integrals[0]!) (by simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction])
    norm_num [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_zpow_of_affine_comp (env "a") (env "b") p hp ang

    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := Toolkit.mul_int_mul_zpow_sub_one t n dn
    linear_combination (norm := skip) (env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.artanh (env "c"*t^n))^(p-1) * (1 + -((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem Section07_03_01.p_eq_pos_int_of_arccoth_power_parts_conditions (env : String → ℝ) (g : ∀ c ∈ rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions[0]! ∈ rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions by simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction])
  have gp := g _ (show rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions[1]! ∈ rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions by simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction])
  norm_num [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_real_integer_exponents : rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.body rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.result rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := Section07_03_01.p_eq_pos_int_of_arccoth_power_parts_conditions env guards
  have hP := (intValue?_eq_some_iff _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n)⁻¹)
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      have q := (Toolkit.hasDerivAt_artanh_inv_and_ne_zero (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).1
      convert q using 1;ring
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      exact (Toolkit.hasDerivAt_artanh_inv_and_ne_zero (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).2
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm,h2,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2] at h ⊢
    tauto
  · have sr := slopes (rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.integrals[0]!) (by simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction])
    norm_num [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_zpow_of_affine_comp (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    apply (((hasDerivAt_id t).mul angle).add (sr.const_mul (env "b"*env "c"*env "n"*env "p")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en,ep]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul]
    have h := Toolkit.mul_int_mul_zpow_sub_one t n dn
    linear_combination (norm := skip) (env "b") * (env "c") * (p:ℝ) * (env "a" + env "b"*Real.artanh ((t^n)⁻¹*(env "c")⁻¹))^(p-1) * (1 + -((env "c")^2*(t^n)^2))⁻¹ * h
    simp only [sub_eq_add_neg]
    ring

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 14224
  description := "RUBI 7.3.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#5"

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

theorem rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.conditions rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body
    rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk0 : ¬ k < 0 := by
    have : (1 : ℝ) < k := hp ▸ hpos
    have : (1 : ℤ) < k := by exact_mod_cast this
    omega
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body →
      w ≠ 0 ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) := by
    intro w h
    simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hD w hw
    have hx : w ^ (-n) * (env "c")⁻¹ ≠ 0 := by
      have := zpow_ne_zero (-n) hB.1
      exact mul_ne_zero this (inv_ne_zero hcz)
    simp [Defined, eval, FieldInterpretation.real, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hB.2.1, hB.2.2,
      hB.1, hcz, zpow_ne_zero n hB.1]
  · filter_upwards with w
    simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #1: lowering `p` by 1. -/
theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.conditions
      rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.body rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.result
      rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * P.pow v n)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p / (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4) ^ 2) = 1 + (-(c ^ 2 * W4 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_real : rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.3.1 #2: lowering `p` by 1. -/
theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.conditions
      rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.body rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.result
      rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * P.pow v n)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp2 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t n = W4 at *
  have hfa1 : 1 + (-(c * W4)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W4 ^ 2))) * (-((c * W4) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W4 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W4 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_real : rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- rubi731r7Old: rewriting as the same integral. -/
theorem rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.conditions
      rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.body rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.result
      rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated_holds_real : rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated_holds_complex : rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- rubi731r8Old: rewriting as the same integral. -/
theorem rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.conditions
      rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.body rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.result
      rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated_holds_real : rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated_holds_complex : rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

