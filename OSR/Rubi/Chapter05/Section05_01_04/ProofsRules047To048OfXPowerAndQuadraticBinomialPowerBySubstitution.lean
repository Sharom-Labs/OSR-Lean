module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19342
  description := "RUBI 5.1.4 #41"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:41" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#41"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.body (rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.conditions[5]! ∈ _ by simp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcsin (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arcsin (env "c"*t)) hb
  have bnd := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, -1 < env "c"*w ∧ env "c"*w < 1 :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (Ioo_mem_nhds bnd.1 bnd.2)
  have rad := one_sub_sq_mul_sq_pos bnd
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have hbase := Real.sin_arcsin bnd.1.le bnd.2.le
  have hroot := Real.cos_arcsin (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at hroot
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+ -((env "c")^2*w^2)) := by rw [he]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := one_sub_sq_mul_sq_pos (c:=env "c") (t:=w) ⟨by assumption,by assumption⟩
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcsin (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcsin (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcsin (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹) t
    have hd := Real.hasDerivAt_arcsin bnd.1.ne' bnd.2.ne
    apply (((hd.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")).congr_deriv
    rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg]
    ring
  · ruleSimp [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19089
  description := "RUBI 5.1.4 #42"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:42" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#42"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.body (rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.conditions[5]! ∈ _ by simp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate])
  ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arccos (env "c"*t)) hb
  have bnd := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
    tauto)
  have openW : ∀ᶠ w in 𝓝 t, -1 < env "c"*w ∧ env "c"*w < 1 :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (Ioo_mem_nhds bnd.1 bnd.2)
  have rad := one_sub_sq_mul_sq_pos bnd
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have hbase := Real.cos_arccos bnd.1.le bnd.2.le
  have hroot := Real.sin_arccos (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at hroot
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+ -((env "c")^2*w^2)) := by rw [he]; ring
  refine ⟨-(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,-(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := one_sub_sq_mul_sq_pos (c:=env "c") (t:=w) ⟨by assumption,by assumption⟩
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arccos (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arccos (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arccos (env "c"*w)) (-(env "b"*env "c")*(Real.sqrt (1+ -((env "c")^2*t^2)))⁻¹) t
    have hd := Real.hasDerivAt_arccos bnd.1.ne' bnd.2.ne
    apply (((hd.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")).congr_deriv
    rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg]
    ring
  · ruleSimp [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

end OSR.Rubi
