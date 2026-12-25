module

public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_01.Lemmas
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule := {rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution with id := rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.id ++ "Nondegenerate", conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.body rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.result rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.substs
  intro env gs t source
  have gE := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have gM := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gM
  have gD := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at gD
  have hc := gs _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions[5]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq_some_iff _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hs
  have dp : 0 < 1+(env "c"*t)^2 := by positivity
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sinh (Real.arsinh (env "c"*t)) = env "c"*t := Real.sinh_arsinh _
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arsinh (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.eventually_ne_zero_of_neg_exponent (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sinh u) (y:=Real.arsinh (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1+(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arsinh _).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn] at hz ⊢
    · change ∀ᶠ u in 𝓝 (Real.arsinh (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals[0]! ∈ rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals by simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution])
    norm_num [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate,rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,substitutedValueAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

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

/-- integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.app2 .add (.var "m") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "d") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9929
  description := "RUBI 7.1.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#8"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_applies_somewhere_real :
    (∀ c ∈ rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions, c.Holds FieldInterpretation.real _root_.OSR.Toolkit.arcsinhSampleAssignment) ∧
    ∀ᶠ w in 𝓝 (2:ℝ), Defined FieldInterpretation.real (Function.update _root_.OSR.Toolkit.arcsinhSampleAssignment "x" w) rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body := by
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · norm_num [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.arcsinhSampleAssignment, one]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    norm_num [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.arcsinhSampleAssignment, one]
    constructor <;> positivity

set_option maxHeartbeats 800000 in
theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body (leftSummandOrSelf rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result)
    (rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[0]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g2 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g3 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[3]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g5 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[5]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g6 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[6]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g0 g2 g3 g5 g6
  have mneg : m<0 := by exact_mod_cast g2
  have npos : 0<n := by exact_mod_cast g5
  have rootpos (w:ℝ) : 0<1+(env "c")^2*w^2 := by positivity
  have fac : env "d"+env "e"*t^2=env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have roots := Real.sqrt_mul g3.le (1+(env "c")^2*t^2)
  have rd := (Real.sqrt_pos.2 g3).ne'
  have rr := (Real.sqrt_pos.2 (rootpos t)).ne'
  have rd2 := Real.sq_sqrt g3.le
  have rr2 := Real.sq_sqrt (rootpos t).le
  obtain ⟨H₁,H₂⟩ := (show (m<0 → env "f"+env "g"*t≠0) ∧ (n<0 → env "a"+env "b"*Real.arsinh (env "c"*t)≠0) by
    have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hh
    tauto)
  have u0 := H₁ mneg
  refine ⟨?_,?_,?_⟩
  · ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF] with v hv
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hv ⊢
    have ux : env "f"+env "g"*v≠0 := by tauto
    grind only
  · ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have du := ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have dm := (hasDerivAt_zpow m _ (Or.inl u0)).comp t du
    have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "e")).const_add (env "d")
    have da := ((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))
    have dn := (hasDerivAt_zpow (n+1) _ (Or.inr (by omega))).comp t da
    apply (((dm.mul dq).mul dn).mul_const _).congr_deriv
    ruleSimp [Function.comp_apply, Pi.mul_apply, id_eq, mul_pow, add_sub_cancel_right]
    rw [zpow_eq_zpow_pred_mul_self (x:=env "f"+env "g"*t) (k:=m) (fun _ => u0),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (m:=n) (by omega)]
    generalize (env "f"+env "g"*t)^(m-1)=M
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=A
    rw [fac, roots]
    generalize Real.sqrt (env "d")=D at rd rd2 ⊢
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at rr rr2 ⊢
    repeat' casesm* _ ∧ _
    rw [g0]
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9926
  description := "RUBI 7.1.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:11" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#11"

/-- integration.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9928
  description := "RUBI 7.1.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#2"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body →
      (j < 0 → env "d" + env "e" * w ≠ 0) := by
    intro w h
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    tauto
  have hd0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS.le, hS.ne']
    tauto
  · filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, he, hm1, hk0]
    tauto
  · simp only [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
      simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R1
    generalize (env "d" + env "e" * t) ^ j = P
    generalize (env "d" + env "e" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body
    rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hnlt : env "n" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
      (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0))
      (by simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, hdpos.le] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hsd⟩, hn1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hn ▸ hnlt
    exact_mod_cast this
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body →
      env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by
    intro w h
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hj0, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  have hA0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, en1, hj1, hAw]
  · filter_upwards [hF] with w hw
    have hAw := hD w hw
    simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz,
      hsd, hn1, hj0, hAw, hdpos.le]
  · simp only [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, en1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ j *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ +
          -(env "g" * env "m") * (env "b" * env "c" * Real.sqrt (env "d") * (env "n" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body =
        (env "f" + env "g" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      (Toolkit.hasDerivAt_real_linear (env "f") (env "g") t)
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hA0)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show k + 1 - 1 = k by ring, Section07_01.sqrt_add_mul_sq_eq_sqrt_mul_sqrt hrel hdpos.le t]
    have eP : (env "f" + env "g" * t) ^ j =
        (env "f" + env "g" * t) ^ (j - 1) * (env "f" + env "g" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" + env "g" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    have eA : (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k + 1) =
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (env "a" + env "b" * Real.arsinh (env "c" * t)) := zpow_add_one₀ hA0 k
    rw [eP, eA]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "f" + env "g" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions
      rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result
      rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_complex : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #11: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, ho2, hl1, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrd := rm.root_pos d (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hal1 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal1]
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (m + (-1)) = P.pow (f + g * t) m / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize P.pow (f + g * t) (m + (-1)) = W3 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize I.root d 2 = z4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.1.5 #18: rewriting as another integral. -/
theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rm : RootOfProductLaws I P) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
      (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
      rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.result
      rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate, rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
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
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.fn UnaryOperation.sinh (I.fn UnaryOperation.arcsinh (c * t)) = c * t := by
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn UnaryOperation.arcsinh (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.sinh x :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (I.fn UnaryOperation.arcsinh (c * t)), P.powDefined (c * f + g * I.fn UnaryOperation.sinh x) m :=
    (((hasDerivAt_fun_comp (f := fun x => x) (fc.sinh _) (hasDerivAt_id' (I.fn UnaryOperation.arcsinh (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.fn UnaryOperation.sinh (I.fn UnaryOperation.arcsinh (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => I.fn UnaryOperation.arcsinh (c * v)) h1
    (hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds (by ring))
    ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + c ^ 2 * d * t ^ 2) 2 = I.root d 2 * I.root (1 + (c * t) ^ 2) 2 := by
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
    exact rm.root _ _ (by tauto) hbbr5.self_of_nhds
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real : rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootOfProductLaws.real
    InverseFunctionValueLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #3: rewriting as the same integral. -/
theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex :=
  rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.1.5 #7: rewriting as another integral. -/
theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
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
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W2 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex :=
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #17: rewriting as another integral. -/
theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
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
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex :=
  rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn2 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k2 + 1) = (c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := d ^ k2 * d * ((c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (a + I.fn .arcsinh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz3])
  have hz4 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp7 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hp9 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn3 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn4 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn3)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn4⟩, (L.root_of_pos _ Hg2).1, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1)) hq1 ?_
  have hs1 := L.root_sq (1 + (c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H9).1))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * I.root d 2)) / I.root (1 + (c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * (c ^ 2 * x ^ 2 + 1))) / (I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hs2 ?_
  have hn5 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn5)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k2 = X5 at *
  generalize (a + X1 * b) ^ k3 = X6 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X7 at *
  generalize I.root d 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real := rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex :=
    rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.conditions rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.body rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.result rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.conditions rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.body
        rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.result rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E)
        (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real_integer_exponents : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents

