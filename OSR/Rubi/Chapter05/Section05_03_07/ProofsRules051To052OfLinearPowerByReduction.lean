module

public import OSR.Rubi.Chapter05.Section05_03_07.RuleLemmas
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.HyperbolicSine
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.InverseTangent
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- `rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate`, with a positive integer `m`: it holds without a cut over ℝ. -/
def rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate : CalculusRule := {Toolkit.linearPowerTimesArccotOfCothNondegenerateRule with
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), Toolkit.conditionFIsNonzero]
  offCutComplex := []}

theorem rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate.conditions rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate.body rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate.result rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule, rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction, Toolkit.ruleWithConditionFNonzero])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq_some_iff _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero])
  have gf := guards Toolkit.conditionFIsNonzero (by simp [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero])
  norm_num [Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReductionNondegenerate, Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at ht
    have hang := ((Toolkit.hasDerivAt_arctan_inv_coth (env "a"+env "b"*t))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres.neg).congr_deriv
    simp only [Function.comp_apply,add_sub_cancel_right,Int.cast_add,Int.cast_one,dbl]
    rw [← em]
    field_simp [gf,mp]
    all_goals ring

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one_ne_zero _root_.OSR.Toolkit.real_sinh_one_ne_zero _root_.OSR.Toolkit.sin_arctan_half_ne_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.coth_one_ne_zero _root_.OSR.Toolkit.cot_arctan_half_eq_two _root_.OSR.Toolkit.cos_arctan_two_ne_zero
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9716
  description := "RUBI 5.3.7 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#49"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.body (leftSummandOrSelf rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.result)
    (rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions[0]! ∈ rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions by simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq_some_iff _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gp := hc _ (show rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions[1]! ∈ rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions by simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate])
  have gd := hc _ (show rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions[2]! ∈ rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate.conditions by simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate])
  norm_num [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, Condition.Holds, eval, Defined, FieldInterpretation.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hz := hF.self_of_nhds
    norm_num [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu] at hz
    have hs : Real.sinh (env "a"+env "b"*t) ≠ 0 := by simpa using hz.2
    have hang := (Toolkit.hasDerivAt_arctan_coth (env "a"+env "b"*t) hs).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]; ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/
