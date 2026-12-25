module

public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

def Section05_01_05.leftFactorOrOne : Expr → Expr | .app2 .mul k _ => k | _ => .int 1

theorem Section05_01_05.m_eq_pos_int_of_arcsin_affine_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.conditions, g.Holds .real env) :
    ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
  have gi := gs _ (show rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.conditions[0]! ∈ rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.conditions by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution])
  have gh := gs _ (show rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.conditions[1]! ∈ rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.conditions by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution])
  norm_num [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution,Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
  obtain ⟨m,hm⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hm
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩

end

section
open OSR OSR.Calculus

def rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate : CalculusRule := {rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution with id := rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.id ++ "Nondegenerate", conditions := [.int (.var "m"), .gt (.var "m") (.int (0))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.body (rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.substs[0]!).2 (Section05_01_05.leftFactorOrOne rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env gs t source
  obtain ⟨m,hm,em⟩ : ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
    have gi := gs (.int (.var "m")) (by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
    have gh := gs (.gt (.var "m") (.int 0)) (by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
    norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
    obtain ⟨m,hm⟩ := gi
    have e := (intValue?_eq_some_iff _ _).1 hm
    exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩
  have hM := (intValue?_eq_some_iff _ m).2 em
  have plus : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  have hc := gs _ (show (.ne (.var "c") (.int 0)) ∈ rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
  simp [Condition.Holds,Defined,eval,FieldInterpretation.real] at hc
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, Defined, eval, FieldInterpretation.real,hM,hn] at h
    tauto)
  have ht := source.self_of_nhds
  norm_num [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution,Defined,eval,FieldInterpretation.real,hM,hn] at ht
  have hz : (env "a"+env "b"*Real.arcsin (env "c"*t))≠0 ∨ 0≤k := by
    by_cases nn:0≤k;exact Or.inr nn;left;exact (show k<0 → _ by tauto) (by omega)
  have trig := Real.sin_arcsin bounds.1.le bounds.2.le
  have trig' := Real.cos_arcsin (env "c"*t)
  have rad : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have fac : env "c" * env "d" + env "e"*(env "c"*t) = env "c"*(env "d"+env "e"*t) := by ring
  have rootEq : 1+ -(env "c"^2*t^2) = 1-(env "c"*t)^2 := by ring
  have rn : Real.sqrt (1 - t^2*(env "c")^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith only [rad])).ne'
  have scalePow : env "c"^(m+1)≠0 := zpow_ne_zero _ hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution,Section05_01_05.leftFactorOrOne,Defined,eval,IsDifferentiable,derivativeExpr,Expr.varList,FieldInterpretation.real,DerivativeLaws.real,hM,hn,plus,scalePow,trig,trig',fac,mul_zpow,rootEq]
  all_goals try grind
  all_goals rw [zpow_add_one₀ hc]
  all_goals field_simp [hc, (Real.sqrt_pos.mpr rad).ne']

theorem Section05_01_05.m_eq_pos_int_of_arccos_affine_subst_conditions (env : String → ℝ) (gs : ∀ g ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions, g.Holds .real env) :
    ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
  have gi := gs _ (show rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions[0]! ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution])
  have gh := gs _ (show rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions[1]! ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution])
  norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
  obtain ⟨m,hm⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hm
  exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩

end

section
open OSR OSR.Calculus

def rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate : CalculusRule := {rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution with id := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.id ++ "Nondegenerate", conditions := [.int (.var "m"), .gt (.var "m") (.int (0))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.body (rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.substs[0]!).2 (Section05_01_05.leftFactorOrOne rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env gs t source
  obtain ⟨m,hm,em⟩ : ∃ m : ℤ, 0 < m ∧ env "m"=(m:ℝ) := by
    have gi := gs (.int (.var "m")) (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
    have gh := gs (.gt (.var "m") (.int 0)) (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
    norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at gi gh
    obtain ⟨m,hm⟩ := gi
    have e := (intValue?_eq_some_iff _ _).1 hm
    exact ⟨m,by exact_mod_cast (show (0:ℝ)<(m:ℝ) by rwa [←e]),e⟩
  have hM := (intValue?_eq_some_iff _ m).2 em
  have plus : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  have hc := gs _ (show (.ne (.var "c") (.int 0)) ∈ rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  simp [Condition.Holds,Defined,eval,FieldInterpretation.real] at hc
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, Defined, eval, FieldInterpretation.real,hM,hn] at h
    tauto)
  have ht := source.self_of_nhds
  norm_num [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Defined,eval,FieldInterpretation.real,hM,hn] at ht
  have hz : (env "a"+env "b"*Real.arccos (env "c"*t))≠0 ∨ 0≤k := by
    by_cases nn:0≤k;exact Or.inr nn;left;exact (show k<0 → _ by tauto) (by omega)
  have trig := Real.cos_arccos bounds.1.le bounds.2.le
  have trig' := Real.sin_arccos (env "c"*t)
  have rad : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have fac : env "c" * env "d" + env "e"*(env "c"*t) = env "c"*(env "d"+env "e"*t) := by ring
  have rootEq : 1+ -(env "c"^2*t^2) = 1-(env "c"*t)^2 := by ring
  have rn : Real.sqrt (1 - t^2*(env "c")^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith only [rad])).ne'
  have scalePow : env "c"^(m+1)≠0 := zpow_ne_zero _ hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution,Section05_01_05.leftFactorOrOne,Defined,eval,IsDifferentiable,derivativeExpr,Expr.varList,FieldInterpretation.real,DerivativeLaws.real,hM,hn,plus,scalePow,trig,trig',fac,mul_zpow,rootEq]
  all_goals try grind
  all_goals rw [zpow_add_one₀ hc]
  all_goals field_simp [hc, (Real.sqrt_pos.mpr rad).ne']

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9607
  description := "RUBI 5.1.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#3"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1400000 in
theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body (leftSummandOrSelf rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    ((rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals[0]!).2) (_root_.OSR.Toolkit.leftFactorOfRightSummandOrOne rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hnpos : 0<kn := by exact_mod_cast g1
  have hL : km<0 → (env "d"+env "e"*t) ≠ 0 := by assumption
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    generalize (env "d"+env "e"*t)^km=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9609
  description := "RUBI 5.1.5 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#4"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1400000 in
theorem rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.body (leftSummandOrSelf rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.result)
    ((rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.integrals[0]!).2) (_root_.OSR.Toolkit.leftFactorOfRightSummandOrOne rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hnpos : 0<kn := by exact_mod_cast g1
  have hL : km<0 → (env "d"+env "e"*t) ≠ 0 := by assumption
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    generalize (env "d"+env "e"*t)^km=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #3: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.conditions
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_complex : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #4: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.conditions
      rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.body rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.result
      rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_complex : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #7: rewriting as another integral. -/
theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions
      rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.body rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.result
      rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.integrals rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.substs :=
        by
  intro env hcs t hF
  simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hfx : P.powDefined (c * d + e * (c * t)) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring]
    exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_of_toInt?_of_ne_zero (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hti1 : I.cos (I.fn UnaryOperation.arcsin (c * t)) = I.root (1 + (-(c * t) ^ 2)) 2 := by
    exact (iv.cos_arcsin _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hti2 : I.sin (I.fn UnaryOperation.arcsin (c * t)) = c * t := by
    exact iv.sin_arcsin _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsin (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arcsin (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsin (c * t)), P.powDefined (c * d + e * I.sin x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.sin _) (hasDerivAt_id' (I.fn UnaryOperation.arcsin (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * d + e * I.sin (I.fn UnaryOperation.arcsin (c * t))) m
      rw [hti2]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arcsin (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs30
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1, hti2]
  have hal1 : P.pow (c * d + e * (c * t)) m = P.pow c m * P.pow (d + e * t) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbbr3 hbbs3 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : c * d + e * (c * t) = z6 at *
  field_simp

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_real : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real
    TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_complex : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #8: rewriting as another integral. -/
theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.body rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.result
      rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.substs :=
        by
  intro env hcs t hF
  simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hfx : P.powDefined (c * d + e * (c * t)) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring]
    exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_of_toInt?_of_ne_zero (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hti1 : I.sin (I.fn UnaryOperation.arccos (c * t)) = I.root (1 + (-(c * t) ^ 2)) 2 := by
    exact (iv.sin_arccos _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hti2 : I.cos (I.fn UnaryOperation.arccos (c * t)) = c * t := by
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arccos (c * t)), P.powDefined (c * d + e * I.cos x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.cos _) (hasDerivAt_id' (I.fn UnaryOperation.arccos (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * d + e * I.cos (I.fn UnaryOperation.arccos (c * t))) m
      rw [hti2]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arccos (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs30
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).fun_neg).congr_deriv ?_
  simp only [hti1, hti2]
  have hal1 : P.pow (c * d + e * (c * t)) m = P.pow c m * P.pow (d + e * t) m := by
    rw [show c * d + e * (c * t) = c * (d + e * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbbr3 hbbs3 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : c * d + e * (c * t) = z6 at *
  field_simp

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real
    TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_complex : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #5: rewriting as the same integral. -/
theorem rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex :=
  rubi05_01_05Rule005LinearPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #6: rewriting as the same integral. -/
theorem rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex :=
  rubi05_01_05Rule006LinearPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.1.5 #13: rewriting as another integral. -/
theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real :=
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex :=
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 5.1.5 #14: rewriting as another integral. -/
theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result
      rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real :=
  rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex :=
  rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k2 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k2
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k2 * (a + I.fn .arcsin (c
      * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k2 : 𝕜) + 1) = b * c * I.root d 2 * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hp6.1, H8, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8))) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H8)))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1 * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .real := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_complex : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .complex :=
    rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (S : PositiveScaleLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.conditions rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.body
        rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.result rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k2 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k2
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k2 * (a + I.fn .arcsin (c
      * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k2 : 𝕜) + 1) = b * c * I.root d 2 * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hp6.1, H8, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8))) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H8)))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsin (c * x) * b) ^ k2 * (f + g * x) ^ k1 * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy_holds_real : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .real :=
    rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .complex :=
    rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution_holds_real : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution_holds_real_integer_exponents : rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitution, rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule007LinearPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_complex : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_real : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution_holds_real_integer_exponents : rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitution, rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate]) (by simp)
    rubi05_01_05Rule008LinearPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real_integer_exponents : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction, rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction, rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction, rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule004LinearPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real_integer_exponents
