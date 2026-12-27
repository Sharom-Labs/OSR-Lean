module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.RuleLemmas
public import OSR.Toolkit.LinearCombinationArctan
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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- `rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate`, with a positive integer `m`: it holds without a cut over ℝ. -/
def rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate : CalculusRule := {Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule with
  conditions := [.int (.var "m"), .gt (.var "m") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), Toolkit.conditionFIsNonzero]
  offCutComplex := []}

theorem rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate.conditions rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate.body rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate.result rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate.integrals
  intro env guards t source
  have one := guards (.int (.var "m")) (by simp [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule, rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction, Toolkit.ruleWithConditionFNonzero])
  obtain ⟨_,m,hm⟩ := one
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq_some_iff _ _).mp hm
  have isu : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have gp := guards (.gt (.var "m") (.int 0)) (by simp [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero])
  have gf := guards Toolkit.conditionFIsNonzero (by simp [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero])
  norm_num [Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real] at gp gf
  have hmpos : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hp : (0:ℤ) ≤ m+1 := by omega
  have mp : env "m"+1 ≠ 0 := by linarith
  have hphase : HasDerivAt (fun w:ℝ => env "a"+env "b"*w) (env "b") t := by
    simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
  have dbl (w:ℝ) : 2*(env "a"+env "b"*w)=2*env "a"+2*env "b"*w := by ring
  refine ⟨?_,fun Φ hΦ => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,List.mem_cons,List.not_mem_nil,or_false] at hi
    subst i
    filter_upwards [source] with w hw
    norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hw ⊢
    grind
  · filter_upwards [source] with w hw
    norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hw ⊢
    all_goals grind
  · simp only [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at hΦ
    norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at hΦ ⊢
    have ht := source.self_of_nhds
    norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReductionNondegenerate, Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,isu] at ht
    have hang := ((Toolkit.hasDerivAt_arctan_inv_tanh (env "a"+env "b"*t) (by tauto))).comp t hphase
    have lin : HasDerivAt (fun w:ℝ => env "e"+env "f"*w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hp)).comp t lin
    have hex := (hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)
    have hres := hΦ.const_mul (env "b"*((env "m"+1)⁻¹*(env "f")⁻¹))
    apply (hex.add hres).congr_deriv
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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

/-- integration.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sech (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9715
  description := "RUBI 5.3.7 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#47"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.body (leftSummandOrSelf rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.result)
    (rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  have hg := hc _ (show rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions[0]! ∈ rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions by simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate])
  obtain ⟨_, m, hm⟩ := hg
  change intValue? (env "m") = some m at hm
  have em := (intValue?_eq_some_iff _ _).mp hm
  have isu : intValue? (env "m"+1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have im1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gp := hc _ (show rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions[1]! ∈ rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions by simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate])
  have gd := hc _ (show rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions[2]! ∈ rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate.conditions by simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate])
  norm_num [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate, Condition.Holds, eval, Defined, FieldInterpretation.real] at gp gd
  have hmp : (0:ℤ) < m := by rw [em] at gp; exact_mod_cast gp
  have hmpos : 0 ≤ m+1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu]; tauto
  · filter_upwards [hF] with v hv
    norm_num [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu] at hv ⊢
    grind
  · have hphase := ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    have hlin := ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hang := (Toolkit.hasDerivAt_arctan_tanh (env "a"+env "b"*t)).comp t hphase
    have hpow := (hasDerivAt_zpow (m+1) (env "e"+env "f"*t) (Or.inr hmpos)).comp t hlin
    norm_num [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, hm, im1, isu]
    apply ((hpow.mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹)).congr_deriv
    simp only [Function.comp_apply, id_eq, add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
    rw [← em]
    rw [show 2*(env "a"+env "b"*t) = 2*env "a"+2*env "b"*t by ring]
    field_simp [gd.1, gd.2]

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

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_of_laws [CharZero 𝕜] (L : ArctanLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.conditions rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.body rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.result rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl, -⟩ := hc
  refine ⟨(L.half v s hs).1, ?_⟩
  rw [L.half_inv v s hs]
  ring

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_real : rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion.HoldsForAllExponents .real := rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion_holds_of_laws ArctanLaws.real

end

end OSR.Rubi
