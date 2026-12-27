module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules001To025
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.app2 .mul (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "n", "p"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .int (.app2 .mul (.int 2) (.var "p")),
    .gt (.app2 .mul (.int 2) (.var "p")) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
  priority := 19640
  description := "RUBI 7.2.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:18" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#18"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.Toolkit OSR.SymbolicDerivative OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body (rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals[0]!).2 (rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep, en] at g0
  have g1 := hcs _ (show rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep, en] at g1
  have g3 := hcs _ (show rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[3]! ∈ _ by simp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep, en] at g3
  have g4 := hcs _ (show rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep, en] at g4
  have hw := hF.self_of_nhds
  ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcosh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have hc : env "c"≠0 := by assumption
  have pint : 0 ≤ kp := by omega
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arcosh (env "c"*t)) hb
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ps : 0 < 1+env "c"*t := by linarith
  have ns : 0 < -1+env "c"*t := by linarith
  have r0 := mul_ne_zero (Real.sqrt_pos.2 ps).ne' (Real.sqrt_pos.2 ns).ne'
  have r2 : (Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))^2 = ((1+env "c"*t)*(-1+env "c"*t)) := by rw [mul_pow, Real.sq_sqrt ps.le, Real.sq_sqrt ns.le]
  have hbase := Real.cosh_arcosh ct.le
  have hroot := Real.sinh_arcosh ct.le
  rw [show (env "c"*t)^2-1=((1+env "c"*t)*(-1+env "c"*t)) by ring, Real.sqrt_mul ps.le] at hroot
  have f1 (w:ℝ) : env "d1"+env "e1"*w=env "d1"*(1+env "c"*w) := by rw [g0]; ring
  have f2 (w:ℝ) : env "d2"+env "e2"*w=(-env "d2")*(-1+env "c"*w) := by rw [g1]; ring
  refine ⟨(env "b"*env "c")⁻¹*((env "d1")^kp*(-env "d2")^kp),(env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have w1 : 0 < 1+env "c"*w := by linarith only [ow]
    have w2 : 0 < -1+env "c"*w := by linarith only [ow]
    have n1 := w1.ne'
    have n2 := w2.ne'
    have ne1 := zpow_ne_zero kp n1
    have ne2 := zpow_ne_zero kp n2
    simp only [f1,f2,mul_zpow]
    ruleSimp [ne1,ne2,n1,n2]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcosh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹) t
    exact hasDerivAt_const_add_mul_arcosh ct
  · ruleSimp [rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, f1, f2]
    simp only [mul_zpow]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 16808
  description := "RUBI 7.2.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:4" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#4"

/-- integration.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "n"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12316
  description := "RUBI 7.2.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real_integer_exponents : rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p, hk_n] at h
  have heq : env "d2" * env "e1" + env "d1" * env "e2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)) (by simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting])
    simpa [Condition.Holds, Defined, eval] using h
  have hprod : ∀ w : ℝ, (env "d1" + env "e1" * w) * (env "d2" + env "e2" * w) = env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 := by
    intro w; linear_combination w * heq
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, i2, hk_p, hk_n] at hw ⊢
    have hp := hprod w
    have key : ∀ k : ℤ, (k < 0 → ¬env "d1" + env "e1" * w = 0) → (k < 0 → ¬env "d2" + env "e2" * w = 0) →
        (k < 0 → ¬env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 = 0) := by
      intro k h1 h2 hk h0; rw [← hp] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact h1 hk h
      · exact h2 hk h
    have := key kp
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals.map (·.1)) Φ "x" w) rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, FieldInterpretation.real, i2, hk_p, hk_n]
    first
      | exact Or.inl trivial
      | (left; rw [mul_assoc ((env "f" * t) ^ km), ← mul_zpow, hprod t])
      | (left; rw [← mul_zpow, hprod t])
      | (left; congr 1; linear_combination (-t) * heq)
      | (left; congr 1; linear_combination t * heq)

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- A bound `1 ≤ c w` holding near `t` holds strictly at `t`. -/
theorem Section07_02_03.one_lt_mul_of_eventually_one_le_mul {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) :
    1 < c * t := by
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  have := Toolkit.one_lt_linear_of_eventually_one_le (c := 0) (d := c) hc (by simpa using h)
  simpa using this

/-- `arcosh (c x)` has derivative `c / (sqrt(1 + c x) sqrt(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_03.hasDerivAt_arcosh_mul {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.body
    rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        0 < env "d" + env "e" * w ^ 2 := by
    intro w h
    simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    refine ⟨h.1.2, h.1.1, ?_⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hA0, -, hT0⟩ := hD t hF.self_of_nhds
  have hct := Section07_02_03.one_lt_mul_of_eventually_one_le_mul (hF.mono fun w hw => (hD w hw).2.1)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  have hfac : ∀ w, env "d" + env "e" * w ^ 2 =
      -env "d" * ((1 + env "c" * w) * (-1 + env "c" * w)) := by
    intro w; rw [he']; ring
  have hdneg : 0 < -env "d" := by
    have hp : 0 < (1 + env "c" * t) * (-1 + env "c" * t) := by
      apply mul_pos <;> linarith
    rw [hfac] at hT0
    exact pos_of_mul_pos_left hT0 hp.le
  have hsd : Real.sqrt (-env "d") ≠ 0 := (Real.sqrt_pos.mpr hdneg).ne'
  have hsq : ∀ w, 1 < env "c" * w → Real.sqrt (env "d" + env "e" * w ^ 2) =
      Real.sqrt (-env "d") * (Real.sqrt (1 + env "c" * w) * Real.sqrt (-1 + env "c" * w)) := by
    intro w hw
    rw [hfac, Real.sqrt_mul hdneg.le, Real.sqrt_mul (by linarith)]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, hnear1] with w hw hw1
    obtain ⟨hAw, -, hTw⟩ := hD w hw
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS1.le,
      hS2.le, hTw.le, hTw.ne', hw1.le]
    exact fun h => hAw (hk1' h)
  · have hev : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.result)
        =ᶠ[𝓝 t]
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (-env "d"))⁻¹ *
          (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) := by
      filter_upwards [hnear1] with w hw1
      have n1 : Real.sqrt (1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hsq w hw1,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    have hA := ((Section07_02_03.hasDerivAt_arcosh_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arcosh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine ((hP.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hEF, hsq t hct, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
    field_simp

theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_real_integer_exponents : rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.conditions rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.body
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.result
  intro env hc t hF
  have he1 : env "e1" = env "c" * env "d1" := by
    have h := hc (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he2 : env "e2" = -env "c" * env "d2" := by
    have h := hc (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")))
      (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        0 < env "d1" + env "e1" * w ∧ 0 < env "d2" + env "e2" * w := by
    intro w h
    simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hs1 : Real.sqrt (env "d1" + env "e1" * w) ≠ 0 := by tauto
    have hs2 : Real.sqrt (env "d2" + env "e2" * w) ≠ 0 := by tauto
    refine ⟨by tauto, by tauto, ?_, ?_⟩
    · exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs1))
    · exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs2))
  obtain ⟨hA0, -, hT1, hT2⟩ := hD t hF.self_of_nhds
  have hct := Section07_02_03.one_lt_mul_of_eventually_one_le_mul (hF.mono fun w hw => (hD w hw).2.1)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  have hf1 : ∀ w, env "d1" + env "e1" * w = env "d1" * (1 + env "c" * w) := by
    intro w; rw [he1]; ring
  have hf2 : ∀ w, env "d2" + env "e2" * w = -env "d2" * (-1 + env "c" * w) := by
    intro w; rw [he2]; ring
  have hd1 : 0 < env "d1" := by
    rw [hf1] at hT1; exact pos_of_mul_pos_left hT1 (by linarith)
  have hd2 : 0 < -env "d2" := by
    rw [hf2] at hT2; exact pos_of_mul_pos_left hT2 (by linarith)
  have hs1 : Real.sqrt (env "d1") ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
  have hs2 : Real.sqrt (-env "d2") ≠ 0 := (Real.sqrt_pos.mpr hd2).ne'
  have hq1 : ∀ w, Real.sqrt (env "d1" + env "e1" * w) =
      Real.sqrt (env "d1") * Real.sqrt (1 + env "c" * w) := by
    intro w; rw [hf1, Real.sqrt_mul hd1.le]
  have hq2 : ∀ w, Real.sqrt (env "d2" + env "e2" * w) =
      Real.sqrt (-env "d2") * Real.sqrt (-1 + env "c" * w) := by
    intro w; rw [hf2, Real.sqrt_mul hd2.le]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, hnear1] with w hw hw1
    obtain ⟨hAw, -, hTw1, hTw2⟩ := hD w hw
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS1.le,
      hS2.le, hTw1.le, hTw2.le, hTw1.ne', hTw2.ne']
    exact ⟨hw1.le, fun h => hAw (hk1' h)⟩
  · have hev : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.result)
        =ᶠ[𝓝 t]
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (env "d1"))⁻¹ *
          (Real.sqrt (-env "d2"))⁻¹ *
          (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ (k + 1) := by
      filter_upwards [hnear1] with w hw1
      have n1 : Real.sqrt (1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, hq1 w, hq2 w,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    have hA := ((Section07_02_03.hasDerivAt_arcosh_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arcosh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine ((hP.const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
          (Real.sqrt (env "d1" + env "e1" * t) * Real.sqrt (env "d2" + env "e2" * t))⁻¹ := by
      simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
    rw [hEF, hq1 t, hq2 t, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
    field_simp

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.3 #1: rewriting as another integral. -/
theorem rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hba.and hbb).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]

theorem rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

/-- 7.2.3 #4: closed form. -/
theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := chc.eventually_sqrt_factors_defined_ne_zero ic hba
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne_zero_of_root_ne_zero hbc.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hbar62 := ic.root_sq _ hbar6.self_of_nhds
  have hbas6u0 := ic.radicand_ne_zero_of_root_ne_zero hbar6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas6.self_of_nhds)
  have hbas60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbar6.self_of_nhds hbas6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n * (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hbar6 hbas6 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z2 at *
  generalize I.root (-1 + c * t) 2 = z3 at *
  generalize I.root (1 + c * t) 2 = z4 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

/-- 7.2.3 #5: closed form. -/
theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.conditions
      rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.body rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have hban := chc.eventually_sqrt_factors_defined_ne_zero ic hba
  have hbar7 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas7 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar9 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas9 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨hbea0, hbeb0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbar72 := ic.root_sq _ hbar7.self_of_nhds
  have hbas7u0 := ic.radicand_ne_zero_of_root_ne_zero hbar7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas7.self_of_nhds)
  have hbas70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas7.self_of_nhds
  have hbar92 := ic.root_sq _ hbar9.self_of_nhds
  have hbas9u0 := ic.radicand_ne_zero_of_root_ne_zero hbar9.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas9.self_of_nhds)
  have hbas90 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (d1 + (c * d1) * x) 2 = 0 ∨ P.powDefined
    (I.root (d1 + c * d1 * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas7
    have hbas90 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas9
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (d2 + (-(c * d2)) * x) 2 = 0 ∨ P.powDefined
    (I.root (d2 + (-(c * d2)) * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar7, hbas7, hbar9, hbas9] with x hba hbb hbc hbd hbe
      hbar7 hbas7 hbar9 hbas9
    have hbb0 := K.ne_zero _ _ hbb
    have hbe0 := hbe.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbas70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas7
    have hbas90 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas9
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbar9.self_of_nhds hbas9u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d1 + c * d1 * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbea0)).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbar7.self_of_nhds hbas7u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d2 + (-(c * d2)) * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_inv hbeb0))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas7u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n * (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar7 hbas7 hbar9 hbas9 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.root (d2 + (-(c * d2)) * t) 2 = z1 at *
  generalize I.root (d1 + c * d1 * t) 2 = z2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z3 at *
  generalize I.root (-1 + c * t) 2 = z4 at *
  generalize I.root (1 + c * t) 2 = z5 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_real : rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_complex : rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.3 #19: rewriting as another integral. -/
theorem rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.body rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #20: rewriting as the same integral. -/
theorem rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #21: rewriting as the same integral. -/
theorem rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_03Rule025TwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_03.hasDerivAt_arcosh_const_mul_of_one_lt {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

/-- `√(1 + c x) √(-1 + c x)` has derivative `c² x / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_03.hasDerivAt_product_of_conjugate_sqrts {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have l1 : HasDerivAt (fun w => 1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have l2 : HasDerivAt (fun w => -1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (-1)
  have u0 : Real.sqrt (1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have w0 : Real.sqrt (-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine ((l1.sqrt (by linarith)).mul (l2.sqrt (by linarith))).congr_deriv ?_
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
  field_simp
  linear_combination c * hu + c * hw

/-- `d + e x²` with `e = -c² d` splits as `(-d) (1 + c x) (-1 + c x)` under a power. -/
theorem Section07_02_03.quadratic_rpow_eq_product_of_linear_rpows {d c p x : ℝ} (hx : 1 < c * x) (h : d < 0 ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = (-d) ^ p * ((1 + c * x) ^ p * (-1 + c * x) ^ p) := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (by linarith) (by linarith)]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem Section07_02_03.rpow_sub_half_eq_mul_inv_sqrt {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem Section07_02_03.pos_of_rpow_three_halves_defined {u : ℝ}
    (h : (∃ n, FieldInterpretation.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm_holds_real : rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm, rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_03Rule005PowerOfLinearInArccoshOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm_holds_real : rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h1 := h (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2"))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h2 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents : rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm, rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1"))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h1 := h (.eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2"))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h2 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_03Rule006PowerOfLinearInArccoshOverTwoSqrtsOfLinearClosedFormNondegenerate_holds_real_integer_exponents
