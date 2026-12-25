module

public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Lemma
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

lemma Section04_01_00_03.reciprocal_square_power (c:ℝ) (k:ℤ) (hc:c≠0) :
    (c⁻¹^2)^(k-1)*(c⁻¹^2)=(c^(2*k))⁻¹ := by
  rw [← zpow_add_one₀ (pow_ne_zero 2 (inv_ne_zero hc)), show k-1+1=k by omega, zpow_mul]
  simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)]
  priority := 19674
  description := "RUBI 4.1.0.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:2" "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.body (rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g2 := hc _ (show rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate])
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g2
  have g3 := hc _ (show rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate])
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g3
  obtain ⟨k,hk⟩ := g2
  have ek := (intValue?_eq_some_iff _ _).1 hk
  have hmrel : km+kn=2*k := by
    have eq : (km:ℝ)+kn = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? ((((km:ℝ)+kn)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have si : Real.sin z≠0 := by tauto
  have tn : Real.tan z≠0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero si co
  have nearT := eventually_ne_nhds tn
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at hw
    tauto
  rn [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,leftFactorOrSelf,em,en,hk,hkpred]
  refine ⟨g3,nearZ,⟨fun _ => Eventually.of_forall fun x => by positivity,fun _ => nearT, nearT.mono fun _ h => zpow_ne_zero _ h⟩,_,dzT,?_⟩
  change (Real.sin z^km)⁻¹*(Real.cos z^kn)⁻¹ =
    (env "f")⁻¹*((1+Real.tan z^2)^(k-1)*(Real.tan z^km)⁻¹)*(1/Real.cos z^2*(env "f"*1))
  have eq := Section04_01_00_03.reciprocal_square_power (Real.cos z) k co
  rw [← hmrel, zpow_add₀ co] at eq
  have pa := zpow_ne_zero km co
  have pb := zpow_ne_zero kn co
  have ps := zpow_ne_zero km si
  rw [Q,Real.tan_eq_sin_div_cos,div_zpow]
  field_simp [g3,co,pa,pb,ps] at eq ⊢
  linear_combination -eq

end

section
open OSR OSR.Calculus

def rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction with
  id := rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.body)
      (neg : m-1 < 0) : (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [RealFunctions.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "a") pair.1
    have v := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "b") pair.2.1
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(-1)) (fun h => False.elim (by omega))
    have explicit := (((up.const_mul ((env "a")*(env "b"))).mul vp).mul_const (((env "f")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b")^2*((env "m")+(env "n")+(-2))*((env "n")+(-1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn3 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at stepn3
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,RealFunctions.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction with
  id := rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.body)
      (neg : n-1 < 0) : (env "b"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : n=0
    · have hscale' := hscale.resolve_right (by rw [en,h]; simp)
      exact mul_ne_zero hscale' (by simp [RealFunctions.sec,H.2.1])
    · exact H.2.2.2 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "a") pair.1
    have v := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "b") pair.2.1
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(1)) (fun h => pair.2.2.1 (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+1)*((env "a")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.csc (env "e"+env "f"*t)) m (fun h => pair.2.2.1 (by omega))
      have stepm6 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.csc (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.2.1 (by omega))
      rw [show (m+(1))+1=(m+(2)) by omega] at stepm6
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) (n+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (n+(-1))+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,RealFunctions.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction with
  id := rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[0]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0))) ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hmM3 : intValue? (env "m"+(-3:ℝ)) = some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ Real.cos (env "e"+env "f"*v) ≠ 0 ∧
      (m<0 → (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have beforeShift (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.body)
      (neg : m-1 < 0) : (env "a"*RealFunctions.csc (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    by_cases h : m=0
    · have hscale' := hscale.resolve_right (by rw [em,h]; simp)
      exact mul_ne_zero hscale' (by simp [RealFunctions.csc,H.1])
    · exact H.2.2.1 (by omega)
  have pair := point t source.self_of_nhds
  have scaleNZ := left_ne_zero_of_mul (pair.2.2.2 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have prev := beforeShift v hv
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.integrals[0]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.integrals by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate])
    norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate,rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hmM3,hmM2,hmM1,hmP1,hmP2,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "a") pair.1
    have v := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "b") pair.2.1
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(1)) (fun h => pair.2.2.2 (by omega))
    have explicit := (((up.const_mul (-(env "a"))).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+1)*((env "b")^2*((env "m")+(env "n")))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.csc (env "e"+env "f"*t)) (m+(-1)) (fun h => beforeShift t source.self_of_nhds (by omega))
      rw [show (m+(-1))+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) n (fun h => pair.2.2.2 (by omega))
      have stepn6 := Toolkit.zpow_succ_eq_mul (env "b"*RealFunctions.sec (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2.2 (by omega))
      rw [show (n+(1))+1=(n+(2)) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4]
      rw [←em,←en,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,RealFunctions.sec,one_div]
      have sn := pair.1
      have co := pair.2.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions[1]! ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions[2]! ∈ rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions[2]! ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions[3]! ∈ rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[2]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions[3]! ∈ rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.conditions by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
  norm_num [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule012PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule012PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule012PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule012PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting with
  id := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [] ++ [(.ne (.var "a") (.int 0)), (.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have guard0 := gs _ (show ((.ne (.var "a") (.int 0))) ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
  have guard1 := gs _ (show ((.ne (.var "b") (.int 0))) ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
  have q0 : intValue? (env "m"+(-1)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "n"+1) = some (n+1) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have q2 : intValue? (-env "m") = some (-m) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q3 : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,q0,q1,q2,q3] at guard0
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,q0,q1,q2,q3] at guard1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.integrals[0]! ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.integrals by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at slope ⊢
    let K := (env "a")^m*(env "a")^m*((env "b")^n*(env "b")^n)
    have localK (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.body) :
        env "a"^2*(env "b"^2)⁻¹*(env "a"*(Real.cos (env "e"+env "f"*v))⁻¹)^(m+ -1)*
          (env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)^(n+1)*(env "a"*Real.cos (env "e"+env "f"*v))^(m+ -1)*
          (env "b"*Real.sin (env "e"+env "f"*v))^(n+1)=K := by
      norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,Defined,eval,FieldInterpretation.real,hm,hn] at hv
      have hc : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
      have hs : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
      dsimp [K]
      simp only [mul_zpow,inv_zpow,zpow_add₀ guard0,zpow_add₀ guard1,zpow_one,zpow_neg_one]
      field_simp [zpow_ne_zero _ hc,zpow_ne_zero _ hs,guard0,guard1]
    apply ((slope.const_mul K).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      rw [localK v hv]
    · dsimp [K]
      simp only [mul_zpow,inv_zpow,mul_inv_rev,inv_inv]
      field_simp [zpow_ne_zero _ guard0,zpow_ne_zero _ guard1]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.3 #12: the prefactor is locally constant. -/
theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.conditions
    rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.body rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.result
      rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  simp only [fc.sec_eq, fc.csc_eq] at *
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a * FieldInterpretation.real.sin (e + f * x)) m :=
    h2.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have h6 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h4.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have ng : ∀ u p : ℝ, PowerExtension.real.powDefined u p →
      PowerExtension.real.powDefined u (-p) ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ := by
    intro u p h
    have := A.mul_int u p (-1) h
    simpa using this
  refine ⟨⟨h5.mono fun x h => (ng _ _ h).1, h6.mono fun x h => (ng _ _ h).1⟩,
    fun Φ h => ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ?_⟩⟩
  have p1 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h5.self_of_nhds h2.self_of_nhds
  have p2 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h6.self_of_nhds h4.self_of_nhds
  have p3 := (p1.fun_mul p2).congr_deriv (show _ = (0 : ℝ) by ring)
  have ef : (fun v => PowerExtension.real.pow (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n * PowerExtension.real.pow
        (a * FieldInterpretation.real.sin (e + f * v)) m *
      PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n) = fun v =>
      PowerExtension.real.pow (a * FieldInterpretation.real.sin (e + f * v)) m * PowerExtension.real.pow
        (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      (PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n *
        PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n) := by
    funext v
    ring
  rw [← ef] at p3
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero p3 h ?_
  have n1 := A.ne_zero _ _ h5.self_of_nhds
  have n2 := A.ne_zero _ _ h6.self_of_nhds
  rw [(ng _ _ h5.self_of_nhds).2, (ng _ _ h6.self_of_nhds).2]
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4103r5` with the condition `f ≠ 0`. -/
def rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction with
    id := rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 2) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m + -1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow (a * I.fn UnaryOperation.csc (e + f * t))
    m / (a * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow (a * I.fn UnaryOperation.csc (e + f * t))
    m / (a * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 1) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + 2) = P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n
    * (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W4 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W5 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4103r6` with the condition `f ≠ 0`. -/
def rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction with
    id := rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #6: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.sec_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbc0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m
    * (a * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (a * I.fn UnaryOperation.csc (e + f * t)) (m + 2) = P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m
    * (a * I.fn UnaryOperation.csc (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq, fc.csc_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 1) = W3 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * (I.sin (e + f * t))⁻¹) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_a : a ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbd_b : b ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_01_00_03.real_pow_neg (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u p ≠ 0 ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ ∧
      PowerExtension.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem Section04_01_00_03.real_powDefined_mul_of_mul_inv (a c p : ℝ) (h : PowerExtension.real.powDefined (a * c⁻¹) p) :
    PowerExtension.real.powDefined (a * c) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · left
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : a * c = a * c⁻¹ * c ^ 2 := by field_simp
    rw [this]; positivity
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h) (inv_eq_zero.not.1
      (right_ne_zero_of_mul h)), k, rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.3 #8: lowering `n` by 2. -/
theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.body
      rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.result rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hg1 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.3 #9: raising `m` by 2. -/
theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.body
      rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.result rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.3 #10: raising `n` by 2. -/
theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.body
      rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.result rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4p.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb20 hb40 hb2c hb4c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.0.3 #14: rewriting as another integral. -/
theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (flip : ∀ a c p, P.powDefined (a * c⁻¹) p → P.powDefined (a * c) p) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.body
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.result rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨⟨hd1, hb1⟩, hd2, hb2⟩ := hF
  have hb3 := hb1.mono fun x h => flip _ _ _ (tri.2.1 _ ▸ h)
  have hb4 := hb2.mono fun x h => flip _ _ _ (tri.2.2.1 _ ▸ h)
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨⟨hb3.mono fun x h => ?_, hb4.mono fun x h => ?_⟩, fun Φ h1 =>
    ⟨⟨⟨⟨⟨Or.inl (pow_ne_zero 2 hb), hd1, hb1m⟩, hd2, hb2p⟩, hb3m⟩, hb4p⟩, ?_⟩⟩
  · exact (neg _ _ h).2.2
  · exact (neg _ _ h).2.2
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 := right_ne_zero_of_mul hb30
  have hs0 := right_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn .sec (e + f * v))
      hb1m.self_of_nhds (hse.const_mul _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn .csc (e + f * v))
      hb2p.self_of_nhds (hcs'.const_mul _))).mul
    (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
      hb3m.self_of_nhds (hc.const_mul _))).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
      hb4p.self_of_nhds (hs.const_mul _))).mul h1 |>.congr_deriv ?_
  simp only [Pi.mul_apply]
  obtain ⟨hV, hV', -⟩ := neg _ _ hb3.self_of_nhds
  obtain ⟨hW, hW', -⟩ := neg _ _ hb4.self_of_nhds
  rw [hV', hW', K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_one _ hb30,
    K.pow_add_one _ hb40]
  generalize P.pow (a * I.cos (e + f * t)) m = V at *
  generalize P.pow (b * I.sin (e + f * t)) n = W at *
  generalize P.pow (a * I.fn .sec (e + f * t)) m = U
  generalize P.pow (b * I.fn .csc (e + f * t)) n = T
  simp only [tri.2.1, tri.2.2.1]
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  field_simp
  ring

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Section04_01_00_03.real_pow_neg
    Section04_01_00_03.real_powDefined_mul_of_mul_inv

/-- #14 fails over `ℂ`: at `a = i`, `b = 1`, `m = 1/2`, `n = 0` and `cos (e + f x) = i`, the base
`a sec` is `1`, but `a cos` is `-1`, on the branch cut. -/
theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  obtain ⟨z, hz⟩ := Complex.cos_surjective Complex.I
  have hsin : Complex.sin z ≠ 0 := by
    intro h0
    have := Complex.sin_sq_add_cos_sq z
    rw [h0, hz, Complex.I_sq] at this
    norm_num at this
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "e" then z else
    if s = "m" then 2⁻¹ else if s = "n" then 0 else 1
  have hcs : ∀ c ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env]
  have hc : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hsin)
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.I * ComplexFunctions.sec (z + v) ∈ Complex.slitPlane := by
    have hcont : ContinuousAt (fun v => Complex.I * (1 / Complex.cos (z + v))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp [hz]))
    exact hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.body := by
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨⟨hc, hb.mono fun _ h => Or.inl h⟩, hs, hs.mono fun _ h => Or.inr
      ⟨by simpa [ComplexFunctions.csc] using h,
      0, by simp⟩⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update, hz] at hI
  obtain ⟨k, hk⟩ := hI.1.resolve_left (by simp [Complex.mem_slitPlane_iff])
  exact Toolkit.complex_half_ne_intCast (-k) (by push_cast; rw [← hk]; ring)

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.x rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.conditions rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.body rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.result
      rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.integrals rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.csc A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), 1, env "a", (I.fn .csc) u,
      one_ne_zero, h0a, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .csc) u) (env "a" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .csc) u) "x" = env "a" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .csc) u := congrArg (fun w
      => env "a" * (I.fn .csc) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .csc) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq, A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, A.csc_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsec hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution .real :=
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution .complex :=
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.x rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.conditions rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.body rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.result
      rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.integrals rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0n : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), 1, env "a", (I.fn .sec) u,
      one_ne_zero, h0a, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .sec) u) (env "a" * (I.fn .sec) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .sec) u) "x" = env "a" * (I.fn .sec) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .sec) u := congrArg (fun w
      => env "a" * (I.fn .sec) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .sec) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq, A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vcsc hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution .real :=
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution .complex :=
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule010CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting_holds_real : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate]) (by simp)
    rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting_holds_real_integer_exponents : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate]) (by simp)
    rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.ne (.var "m") (.int 0)))]
    (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule008CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction_holds_real_integer_exponents : rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_03Rule009CscPowerTimesSecPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution_holds_real_integer_exponents : rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitution, rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_03Rule002CscPowerTimesSecPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule005CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule005CscPowerTimesSecPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule006CscPowerTimesSecPowerReduction, rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_03Rule006CscPowerTimesSecPowerReductionNondegenerate_holds_real

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.1.0.3 #7: lowering `m` by 2. -/
theorem rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.conditions
      rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.body
      rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.result rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hm, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + -1 = 0 := fun h => hm (by linear_combination h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have hse := hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hb4m.self_of_nhds (hse.const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (b * I.fn UnaryOperation.sec (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + -1 = w1 at *
  field_simp
  subst hw1
  clear hm hn2 hg1 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_real : rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction.HoldsForAllExponents .complex :=
  rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.conditions rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.body rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.result rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (a ^ 2) (m + -1 * 1) _ := (PowerHasValue.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (a * I.sin (e + f * x)) (m + -1 * 1) ((P.pow (a * (I.sin (e + f * x))⁻¹) m *
      (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1)) := (Mo.mul
      (Mo.inv hp1) hc1).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn4 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hc2 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (b * I.cos (e + f * x)) (n + 1) ((P.pow (b * (I.cos (e + f * x))⁻¹) n * (b *
      (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) := (Mo.mul (Mo.inv hp2) hc2).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); have hz1 : b ≠ 0 :=
        hn4; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := m + -1 * 1 + -1) (r := P.pow (a *
      (I.sin (e + f * x))⁻¹) m * ((a * (I.sin (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + 1 + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n) 1 0 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := a * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1) *
      (a * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.shift (v := a * I.sin (e + f * x)) (e := -1 * m) (r := ((P.pow (a * (I.sin
      (e + f * x))⁻¹) m * (a * (I.sin (e + f * x))⁻¹)⁻¹)⁻¹ * P.pow (a ^ 2) (m + -1 * 1))⁻¹ *
      (a * I.sin (e + f * x))⁻¹) (-1) (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp10 := L.shift (v := b * I.cos (e + f * x)) (e := -1 * n) (r := ((P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹))⁻¹ * P.pow (b ^ 2) (n + 1))⁻¹ * (b * I.cos
      (e + f * x))) (-1) 1 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  have hn7 : b ^ 2 ≠ 0 := by
    rw [show b ^ 2 = b ^ 2 by ring]
    exact pow_ne_zero _ hn4
  refine ⟨⟨hp9.1, hp10.1⟩, ⟨⟨⟨⟨⟨hn7, H1, hp1.1⟩, H3, hp2.1⟩, hp3.1⟩, hp4.1⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hc3 : PowerHasValue P (a ^ 2) (m + -1 * 1) _ := (PowerHasValue.of (Mo.sq (m + -1 * 1) (u :=
      a) hn1)).congr (by first | ring1 | (field_simp <;> ring))
  have hm3 : PowerHasValue P (a ^ 2) (m + -1 * 1) (P.pow (a ^ 2) (m + -1 * 1)) := hc3.congr
      (by have hz0 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp11 := L.shift (v := a ^ 2) (e := m + -1 * 1) (r := P.pow (a ^ 2)
      (m + -1 * 1)) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hc4 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn4)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm4 : PowerHasValue P (b ^ 2) (n + 1) (P.pow (b ^ 2) (n + 1)) := hc4.congr (by
      have hz0 : b ≠ 0 := hn4; first | ring1 | (field_simp <;> ring))
  have hp12 := L.shift (v := b ^ 2) (e := n + 1) (r := P.pow (b ^ 2) (n + 1)) 1 0 hm4.1 rfl
      (by push_cast; ring) (by
          rw [hm4.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a ^ 2) (m + -1 * 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b ^ 2) (n + 1) ≠ 0 := (L.pow_ne hc2.1)
  have hx6 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a ^ 2) (m + -1 * 1) = X5 at *
  generalize P.pow (b ^ 2) (n + 1) = X6 at *
  field_simp
  ring

theorem rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := rubi04_01_00_03Rule013CscPowerTimesSecPowerRewriting_holds_of_laws InterpretationLaws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting with
  id := rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0), .or (.int (.var "n")) (.gt
      (.app2 .mul (.var "a") (.var "b")) (.int 0))] }

theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.result rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, Ho1⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := n) (r := (P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹) (-1) 0 H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show b * (I.cos (e + f * x))⁻¹ = b * (1 / I.cos (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : 1 / b ≠ 0 := by
    rw [show 1 / b = (1) / (b) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn3 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show a * (I.sin (e + f * x))⁻¹ = a * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hc1 : PowerHasValue P (a / b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm1 : PowerHasValue P (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) n ((P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow (a / b) n)) :=
      (Mo.mul (Mo.inv hp1) (Mo.mul (PowerHasValue.of H4) hc1)).congr (by
      have hz0 : a ≠ 0 := hn3; have hz1 : b ≠ 0 := hn1; have hz2 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); have hz3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); first | ring1 |
        (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n) (r := (P.pow (a *
      (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (-n) + -1) (r := P.pow (a * (I.sin
      (e + f * x))⁻¹) (-n) * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := P.pow (b * (I.cos
      (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := n + -1) (r := (P.pow
      (a * (I.sin (e + f * x))⁻¹) (-n))⁻¹⁻¹ * (P.pow (b * (I.cos (e + f * x))⁻¹) n * P.pow
      (a / b) n) * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp2.1⟩, ⟨⟨⟨⟨H1, H2⟩, H3, H4⟩, ⟨(L.fn.tan_of _
      (L.fn.sec_ne _ H3)), hp2.1⟩, mul_ne_zero (inv_ne_zero (inv_ne_zero ((L.pow_ne H2))))
      (mul_ne_zero ((L.pow_ne H4)) ((L.pow_ne hc1.1)))⟩, ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl,
      fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩, fun _ => FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _
      (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (a / b) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / b) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (a / b) n (P.pow (a / b) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn1; have hz1 : a ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := a / b) (e := n) (r := P.pow (a / b) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (a / b) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (a * (I.sin (e + f * x))⁻¹) (-n) ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (b * (I.cos (e + f * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) (-n) = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a / b) n = X5 at *
  field_simp
  ring

theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_real : rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
