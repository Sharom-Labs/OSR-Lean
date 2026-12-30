module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19387
  description := "RUBI 7.2.4 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:38" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#38"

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
theorem rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body (rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals[0]!).2 (rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions[5]! ∈ _ by simp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
  ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arcosh (env "c"*t)) ≠0 := by assumption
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
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arcosh (env "c"*t)) hb
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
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
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fac (w:ℝ) : env "d"+env "e"*w^2=(-env "d")*((1+env "c"*w)*(-1+env "c"*w)) := by rw [he]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(-env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF,openW] with w hw ow
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have w1 : 0 < 1+env "c"*w := by linarith only [ow]
    have w2 : 0 < -1+env "c"*w := by linarith only [ow]
    have n1 := w1.ne'
    have n2 := w2.ne'
    have ne1 := zpow_ne_zero kp n1
    have ne2 := zpow_ne_zero kp n2
    simp only [fac,mul_zpow]
    ruleSimp [ne1,ne2,n1,n2]
    refine ⟨⟨⟨fun _ => hc, hb, zpow_ne_zero (km+1) hc⟩, fun hk => False.elim ((not_lt_of_ge pint) hk)⟩, Or.inl ?_, ow.le⟩
    field_simp [ne1, ne2]
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arcosh (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arcosh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+env "c"*t)*Real.sqrt (-1+env "c"*t))⁻¹) t
    exact hasDerivAt_const_add_mul_arcosh ct
  · ruleSimp [rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "finishCoefficient" : tactic =>
  `(tactic| simp only [mul_inv_rev] <;> ring_nf <;> simp)

theorem Section07_02_04.sqrt_div_sqrt_eq_inv_sqrt_scale {z u L : ℝ} (hz : 0 < z) (hu : 0 < u) (he : u = L*z) :
    0 < L ∧ Real.sqrt z * (Real.sqrt u)⁻¹ = (Real.sqrt L)⁻¹ := by
  have hl : 0 < L := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hz.le]
  refine ⟨hl, ?_⟩
  rw [he, Real.sqrt_mul hl.le, mul_inv_rev]
  field_simp [(Real.sqrt_pos.mpr hz).ne', (Real.sqrt_pos.mpr hl).ne']

theorem Section07_02_04.sqrt_sq_sub_one_eq_product {z : ℝ} (hz : 1 < z) :
    Real.sqrt (z^2-1) = Real.sqrt (1+z) * Real.sqrt (-1+z) := by
  rw [← Real.sqrt_mul (by linarith : 0 ≤ 1+z)]
  congr 1
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 3)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.pow (.var "f") (.int 3)) (.app2 .add (.var "m") (.int 3))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 3))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int (-3)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11978
  description := "RUBI 7.2.4 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:42" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#42"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.body (leftSummandOrSelf rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.result)
    (rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "m") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk] at ht
  have ek := (intValue?_eq_some_iff _ _).mp hk
  have ik1 : intValue? (env "m"+1) = some (k+1) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ik3 : intValue? (env "m"+3) = some (k+3) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g2 := hc _ (show rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions[2]! ∈ rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate])
  ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3, Condition.Holds] at g2
  have g3 := hc _ (show rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions[3]! ∈ rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate])
  ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3, Condition.Holds] at g3
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3] at hw
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3] at hdom
  have hx : t ≠ 0 := by intro hz; norm_num [hz] at ht
  have hf : env "f" ≠ 0 := g3.1
  have hbase := mul_ne_zero hf hx
  have den3 : env "m"+3 ≠ 0 := by intro h; apply g2; linarith
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3] at hw ⊢
    grind
  · have hang := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") ht
    have hlin := (hasDerivAt_id t).const_mul (env "f")
    have hp1 := (hasDerivAt_zpow (k+1) _ (Or.inl hbase)).comp t hlin
    have hp3 := (hasDerivAt_zpow (k+3) _ (Or.inl hbase)).comp t hlin
    ruleNorm [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, ik3, i3]
    have hd1 := (((hp1.const_mul (env "d")).mul hang).mul_const ((env "m"+1)⁻¹*(env "f")⁻¹))
    have hd3 := (((hp3.const_mul (env "e")).mul hang).mul_const ((env "m"+3)⁻¹*(env "f"^3)⁻¹))
    apply (hd1.add hd3).congr_deriv
    simp only [Function.comp_apply, Int.cast_add, Int.cast_one,
      Int.cast_ofNat, mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    rw [show k+3-1 = k+2 by omega]
    rw [zpow_add₀ hbase k 1, zpow_add₀ hbase k 2, zpow_add₀ hbase k 3]
    simp only [zpow_ofNat]
    field_simp [g3.1, g3.2, den3]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 11986
  description := "RUBI 7.2.4 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:43" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#43"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.body (leftSummandOrSelf rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.result)
    (rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hk : intValue? (env "p") with _ | k
  · have ht := hF.self_of_nhds
    ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk] at ht
  have ek := (intValue?_eq_some_iff _ _).mp hk
  have ik1 : intValue? (env "p"+1) = some (k+1) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g2 := hc _ (show rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.conditions[2]! ∈ rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.conditions by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate])
  ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2, Condition.Holds] at g2
  have interior : ∀ᶠ v in 𝓝 t, 1 ≤ env "c"*v := by
    filter_upwards [hF] with w hw
    ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2] at hw
    tauto
  have ht := Toolkit.one_lt_mul_of_eventually_one_le interior
  have gtNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (eventually_gt_nhds ht)
  have hdom := hF.self_of_nhds
  ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2] at hdom
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2]
    grind
  · filter_upwards [hF, gtNear] with w hw hg
    have hplus : 0 < 1+env "c"*w := by linarith
    have hminus : 0 < -1+env "c"*w := by linarith
    have nr1 := (Real.sqrt_pos.2 hplus).ne'
    have nr2 := (Real.sqrt_pos.2 hminus).ne'
    ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2] at hw ⊢
    grind
  · have hang := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") ht
    have hlin := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
    have hb : env "d"+env "e"*t^2 ≠ 0 ∨ 0 ≤ k+1 := by
      by_cases h : k < 0
      · left; exact hdom.1 h
      · right; omega
    have hpow := (hasDerivAt_zpow (k+1) _ hb).comp t hlin
    ruleNorm [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hk, ik1, im, i2]
    apply ((hpow.mul hang).mul_const ((env "p"+1)⁻¹*((env "e")⁻¹*(1/2)))).congr_deriv
    simp only [Function.comp_apply, Pi.pow_apply, id_eq, Int.cast_add, Int.cast_one,
      mul_one, add_sub_cancel_right, mul_inv_rev] 
    rw [← ek]
    norm_num
    field_simp [g2.1, g2.2]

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

/-- 7.2.4 #42: raising `m` by 1. -/
theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.body rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.result
      rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hcs
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 3) :=
    hba.mono fun x h => K.defined_of_eq_add_int (3) h (by push_cast; ring)
  have hg1 : ¬(f) ^ 3 = 0 := by grind
  have hg2 : ¬m + 3 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2
    have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 3) = P.pow (f * t) m * (f * t) ^ 3 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 3 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 hd2 h1 hp1 hp2
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W1 at *
  generalize P.pow (f * t) (m + 3) = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_complex : rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

/-- 7.2.4 #43: raising `p` by 1. -/
theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.body rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.result
      rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2, hbbr4, hbbs4] with x hba hbb hbbr2 hbbs2 hbbr4 hbbs4
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2
    have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hbbr4 hbbs4 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_complex : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.4 #44: rewriting as another integral. -/
theorem rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #45: rewriting as the same integral. -/
theorem rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule054XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #46: rewriting as the same integral. -/
theorem rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule055XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction_holds_real : rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h1 := h (.ne (.var "m") (.int (-3))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h1 := h (.ne (.var "m") (.int (-3))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_real : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction, rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.result rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c * x + 1)) * h)
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c
      * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c * x - 1)) * h)
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c
      * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1
      * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c
      * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c
      * x + 1) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H11, H12⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, H9, hp2.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
    have hx2 : P.pow (a + b * I.fn .arccosh (c * x)) n ≠ 0 := (L.pow_ne H12)
    have hx3 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    have hx5 : (c * x - 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx6 : (c * x + 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx7 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    have hn4 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
    have hs1 := L.root_sq _ hr1
    have hn6 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
      rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
    have hd1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn6
    generalize I.fn .arccosh (c * x) = X1 at *
    generalize P.pow (f * x) m = X2 at *
    generalize P.pow (a + b * X1) n = X3 at *
    generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
    generalize d ^ k1 = X6 at *
    generalize (c * x - 1) ^ k1 = X7 at *
    generalize (c * x + 1) ^ k1 = X8 at *
    obtain rfl : d = X4 ^ 2 / (-(c ^ 2
        * x ^ 2) + 1) := (eq_div_iff hd1).2 (by linear_combination -hs1)
    have hv_hs1 := (div_ne_zero_iff.1 H3).1
    generalize eD1 : c * x - 1 = D1 at *
    generalize eD2 : c * x + 1 = D2 at *
    field_simp
    subst eD1 eD2
    field_simp
    ring
  · rw [hsg]
    have hx1 : P.pow (f * x) m ≠ 0 := (L.pow_ne H9)
    have hx2 : P.pow (a + b * I.fn .arccosh (c * x)) n ≠ 0 := (L.pow_ne H12)
    have hx3 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    have hx5 : (c * x - 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
    have hx6 : (c * x + 1) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx7 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    have hn4 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
    have hs1 := L.root_sq _ hr1
    have hn6 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
      rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
    have hd1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn6
    generalize I.fn .arccosh (c * x) = X1 at *
    generalize P.pow (f * x) m = X2 at *
    generalize P.pow (a + b * X1) n = X3 at *
    generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
    generalize d ^ k1 = X6 at *
    generalize (c * x - 1) ^ k1 = X7 at *
    generalize (c * x + 1) ^ k1 = X8 at *
    obtain rfl : d = X4 ^ 2 / (-(c ^ 2
        * x ^ 2) + 1) := (eq_div_iff hd1).2 (by linear_combination -hs1)
    have hv_hs1 := (div_ne_zero_iff.1 H3).1
    generalize eD1 : c * x - 1 = D1 at *
    generalize eD2 : c * x + 1 = D2 at *
    field_simp
    subst eD1 eD2
    field_simp
    ring

theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real := rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_02_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨rfl, rfl, ⟨k1, hi1⟩, Hg2, -, -, H1, H2, hn0, H3, H4, -, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : d1 ^ (k1 - 1) = d1 ^ k1
      * d1⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn0 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c
      * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + c * d1 * x) ^ (k1 - 1) = d1 ^ k1 * d1⁻¹ * ((c * x + 1) ^ k1 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + c * d1 * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d1 + c * d1 * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d1 + c * d1
      * x) 2 * (d1 ^ k1 * d1⁻¹ * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H5 (by linear_combination -c * h)
  have hz4 : d2 ^ (k1 - 1) = d2 ^ k1
      * d2⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c
      * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + -1 * c * d2 * x) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d2 ^ k1 * d2⁻¹)
      * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) := by
    rw [show d2 + -1 * c * d2 * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d2 + -1 * c * d2
      * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (d2 + -1 * c * d2 * x) 2 * ((-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (d2 ^ k1 * d2⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹))) (k1 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_zpow_eq (v := d1 + c * d1 * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k1
      * (c * x + 1) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + c * d1 * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp4 := L.pow_eq_of_zpow_eq (v := d2 + -1 * c * d2 * x) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k1 * d2 ^ k1 * (c * x - 1) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + -1 * c * d2 * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn4 : I.root (d1 + c * d1 * x) 2 * I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := by
    rw [show I.root (d1 + c * d1 * x) 2 * I.root (d2 + -1 * c * d2 * x) 2 = I.root (d2 + -1 * c
        * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, H13⟩, ⟨hr1, hr2⟩, hn4⟩, ⟨H9, hp3.1⟩, hp4.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + -1 * c * d2 * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + c * d1 * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := hn0
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := hn0
    have hx3 : I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + c * d1 * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c * x + 1) ^ k1 * (c
            * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1 * I.root (d1 + c * d1 * x) 2 / (d1 * d2
            * I.root (d2 + -1 * c * d2 * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c
            * x + 1) ^ k1 * (c * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1) / (d1 * I.root (d2 + -1 * c
            * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + -1 * c * d2 * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + c * d1 * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := hn0
    have hn5 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn6 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn8 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := hn0
    have hx3 : I.root (d2 + -1 * c * d2 * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + c * d1 * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c * x + 1) ^ k1 * (c
            * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1 * I.root (d1 + c * d1 * x) 2 / (d1 * d2
            * I.root (d2 + -1 * c * d2 * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f * x) m * (c
            * x + 1) ^ k1 * (c * x - 1) ^ k1 * d1 ^ k1 * d2 ^ k1) / (d1 * I.root (d2 + -1 * c
            * d2 * x) 2 * I.root (d1 + c * d1 * x) 2 * (c * x + 1)))) * hq_2

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real := rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The original tests already imply the nonzero written divisor. -/
theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction_holds_complex :
    rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction.HoldsForAllExponents .complex := by
  intro env h
  refine rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_holds_complex env ?_
  intro c hc
  simp only [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h _ (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
  · exact h _ (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
  · exact h _ (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
  · have hf := h (.ne (.var "f") (.int 0)) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
    have hm := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReduction])
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hf hm ⊢
    exact ⟨hf, fun hz => hm (by linear_combination hz)⟩

end

end OSR.Rubi
