module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.InverseHyperbolicSamples
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_01_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19373
  description := "RUBI 7.1.4 #21"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#21"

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
theorem rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals[0]!).2 (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[5]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠0 := by assumption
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
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arsinh (env "c"*t)) hb
  have rad (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have r0 := (Real.sqrt_pos.2 (rad t)).ne'
  have r2 := Real.sq_sqrt (rad t).le
  have hbase := Real.sinh_arsinh (env "c"*t)
  have hroot := Real.cosh_arsinh (env "c"*t)
  rw [mul_pow] at hroot
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+(env "c")^2*w^2) := by rw [g0]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := rad w
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t
    apply (((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))).congr_deriv
    rw [mul_pow]
    ring
  · ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_not_holds_real_integer_exponents : ¬ rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.result rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo true false) (1/2) Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.1 Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.2.1
  exact ⟨rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals[0]!, by simp [rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction],Toolkit.false_of_arcsinh_log_weight_residual_defined _ Toolkit.arcsinh_over_x_reduction_nonvacuous_at_sample.1 (1/2)⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions[0]! ∈ rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions by simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
  have g1:=gs _ (show rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions[1]! ∈ rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions by simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
  have g2:=gs _ (show rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions[2]! ∈ rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions by simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
  norm_num [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq_some_iff _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*((env "c")^2) := by linarith
  have pos : 0<1+((env "c")^2)*t^2 := by positivity
  have hs:=source.self_of_nhds
  norm_num [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt 1 (env "d") (env "d") ((env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arsinh (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arsinh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arsinh (env "c"*t)).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢;grind
  · have sr:=slopes _ (show rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals[0]!∈rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals by simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
    have ss:=slopes _ (show rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals[1]!∈rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals by simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
    norm_num [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,hm1,hm2,assignmentWithIntegralValues] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.hasDerivAt_monomial_mul_sqrt_mul_power_recurrence R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.hasDerivAt_sqrt_const_add_mul_sq _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + (env "c")^2*z^2)=S at nz ⊢
    field_simp [nz,hf,hcM]

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate` used for other variants. -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))] }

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
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.result) ((rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have hB (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have hsr := (Real.sqrt_pos.2 (hB t)).ne'
  have hsq := Real.sq_sqrt (hB t).le
  have hdV : HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w))
      (env "b"*env "c"*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t := by
    apply (((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t (hasDerivAt_real_const_mul_id (env "c") t)).const_mul _).const_add _)).congr_deriv
    rw [mul_pow]
    ring
  have hnneg : kn < -1 := by exact_mod_cast g1
  have rel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have imrel : km = -2*kp-1 := by exact_mod_cast rel
  have he : env "e" = ((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = env "d"*(1+(env "c")^2*t^2) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have domv : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠ 0 := by assumption
  have domd : kp<0 → env "d"≠0 := by intro hi hz; apply domq hi; rw [fact,hz,zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF] with w hw
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sb := hB w
    have hsf := (Real.sqrt_pos.mpr sb).ne'
    have sbne := sb.ne'
    have sble := sb.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmpred : km-1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have below : km<1 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have vn : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := by assumption
    have vs : kn+1<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := fun hh => vn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    have hq := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) kp domq
    have hr := (Toolkit.hasDerivAt_real_even_quadratic 1 ((env "c")^2) t).sqrt (hB t).ne'
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV (kn+1) (by intro hh; exact domv (by omega))
    have hz := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (hasDerivAt_real_const_mul_id (env "f") t) km domz
    apply ((((hz.mul hr).mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domv, zpow_eq_zpow_pred_mul_self (x:=(env "f"*t)) (k:=km) (by intro h; exact domz (by omega))]
    rw [fact]
    simp only [mul_zpow]
    rw [zpow_eq_zpow_pred_mul_self (x:=(1+(env "c")^2*t^2)) (k:=kp) (fun _ => (hB t).ne')]
    generalize (1+(env "c")^2*t^2)^(kp-1)=P
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at hsr hsq ⊢
    rw [he]
    by_cases hpzero : kp=0
    · subst kp
      simp at rel ⊢
      rw [rel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · rw [zpow_eq_zpow_pred_mul_self (x:=env "d") (k:=kp) (fun h => domd (by omega))]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [rel]
      ring_nf
      simp only [hsq]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy_applies_somewhere_real : Section07_01_04.RealRuleAppliesAtTwo rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy (Section07_01_04.inverseHyperbolicSampleAssignment (-1) (-2) (1)) := by
  constructor
  · intro c hc
    simp only [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

/-- `rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate`, stated through its shared definition. -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  show ¬ rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.conditions rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.result rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.integrals
  have w := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "n")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "m")) (.int 0)]
  priority := 12325
  description := "RUBI 7.1.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ii : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  have en := (intValue?_eq_some_iff _ _).mp hn
  have hm1 : intValue? (env "m"+ -1) = some (m-1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+ -2) = some (m-2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+ -1) = some (n-1) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have g0 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[0]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g1 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[1]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g3 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[3]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g4 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[4]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ii, im] at g0 g1 g3 g4
  have mpos : (1:ℤ) < m := by rw [em] at g3; exact_mod_cast g3
  have npos : (0:ℤ) < n := by rw [en] at g1; exact_mod_cast g1
  have hD := hF.self_of_nhds
  ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ii, im, hm, hn] at hD
  have radpos : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    have hh := Real.sqrt_eq_zero'.2 h
    tauto
  have fac (x : ℝ) : env "d"+env "e"*x^2 = env "d"*(1+env "c"^2*x^2) := by rw [g0]; ring
  have positive (x : ℝ) : 0 < 1+env "c"^2*x^2 := by positivity
  have dpos : 0 < env "d" := (mul_pos_iff_of_pos_right (positive t)).mp ((fac t) ▸ radpos)
  have cne : env "c" ≠ 0 := by intro hz; simp [hz] at g0; exact g4.1 g0
  have roots (x : ℝ) : Real.sqrt (env "d"+env "e"*x^2) =
      Real.sqrt (env "d")*Real.sqrt (1+env "c"^2*x^2) := by rw [fac, Real.sqrt_mul dpos.le]
  have hroots (x : ℝ) : Real.sqrt (1+env "c"^2*x^2) ≠ 0 := (Real.sqrt_pos.2 (positive x)).ne'
  have rd := (Real.sqrt_pos.2 dpos).ne'
  constructor
  · intro i hi
    simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with v hv <;>
      ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢ <;> grind only
  · intro Φ hΦ
    have hI := hΦ _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[0]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    have hJ := hΦ _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[1]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    constructor
    · filter_upwards [hF] with v hv
      have hh := positive v
      ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, assignmentWithIntegralValues, Defined, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢
      grind only
    · ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, assignmentWithIntegralValues, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hI hJ ⊢
      have ratio (w : ℝ) : Real.sqrt (1+env "c"^2*w^2) * (Real.sqrt (env "d"+env "e"*w^2))⁻¹ =
          (Real.sqrt (env "d"))⁻¹ := by rw [roots]; field_simp [rd, hroots w]
      simp only [ratio]
      have hl := (hasDerivAt_id t).const_mul (env "f")
      have hp := (hasDerivAt_zpow (m-1) (env "f"*t) (Or.inr (by omega))).comp t hl
      have hd := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
      have hroot := hd.sqrt radpos.ne'
      have ha := (((RealDerivatives.hasStrictDerivAt_arsinh (env "c"*t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
      have hu := (hasDerivAt_zpow n (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t ha
      have hE := ((((hp.const_mul (env "f")).mul hroot).mul hu).mul_const ((env "m")⁻¹*(env "e")⁻¹))
      have hC := (hI.const_mul (env "b"*env "f"*env "n"*((env "m")⁻¹*(env "c")⁻¹)*(Real.sqrt (env "d"))⁻¹)).neg
      have hK := (hJ.const_mul (env "f"^2*(env "m"+ -1)*((env "m")⁻¹*(env "c"^2)⁻¹))).neg
      apply ((hE.add hC).add hK).congr_deriv
      ruleNorm [Function.comp_apply, id_eq, Pi.pow_apply, Pi.mul_apply, mul_pow, ← em, ← en]
      have hx1 : (env "f"*t)^(m-1) = (env "f"*t)^(m-2)*(env "f"*t) := by
        simpa only [show m-2+1=m-1 by omega] using (real_zpow_add_one_of_neg_imp_ne_zero (x:=env "f"*t) (m:=m-2) (by omega))
      have hx := zpow_eq_zpow_pred_mul_self (x:=env "f"*t) (k:=m) (by omega)
      have hn' := zpow_eq_zpow_pred_mul_self (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (k:=n) (by omega)
      simp only [show m-1-1=m-2 by omega, hx, hx1, hn', roots]
      have Q0 := hroots t
      have Qsq := Real.sq_sqrt (positive t).le
      have Dsq := Real.sq_sqrt dpos.le
      generalize (env "f"*t)^(m-2) = P
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^(n-1) = U
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t)) = V
      generalize Real.sqrt (env "d") = D at rd Dsq ⊢
      generalize Real.sqrt (1+env "c"^2*t^2) = Q at Qsq Q0 ⊢
      rw [g0]
      field_simp [rd, Q0, cne, dpos.ne', g4.2]
      grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected : CalculusRule := { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate with
  id := "integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected"
  provenance := { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_real_integer_exponents : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.Holds .real := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19053
  description := "RUBI 7.1.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:1" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#1"

/-- integration.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9925
  description := "RUBI 7.1.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:23" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#23"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.conditions
    rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals
    rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hn] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs "x" "I1" t =
      Real.arsinh (env "c" * t) := by
    simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real]
    · filter_upwards with u
      simp [Defined, eval, FieldInterpretation.real, hkn, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            Real.tanh (Real.arsinh (env "c" * t))) (Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_arsinh_mul (env "c") t)).const_mul (env "e")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result) =
          fun w => (env "e")⁻¹ * Φ "I1" (Real.arsinh (env "c" * w)) := by
        funext w
        simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body =
          t * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            (env "d" + env "e" * t ^ 2)⁻¹ := by
        simp [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hQ : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hS2 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 :=
        Real.sq_sqrt hQ.le
      have hcz : env "c" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      have hd : env "d" ≠ 0 := by
        intro h; apply hW; rw [hrel, h]; ring
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh, mul_pow, hrel]
      have hD1 : env "d" + env "c" ^ 2 * env "d" * t ^ 2 ≠ 0 := by rwa [hrel] at hD0
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 + env "c" ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
      field_simp
      rw [hS2]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.conditions rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hW'
  obtain ⟨he, hp1⟩ := hW'
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have ep1 : intValue? (env "p" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hDw := hD w hw
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hS.le, hS.ne']
    exact fun h => hDw (hj1' h)
  · filter_upwards [hF] with w hw
    have hDw := hD w hw
    simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hp1]
    exact fun h => hDw (hj1' h)
  · simp only [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (j + 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) * (2 * env "e" * (env "p" + 1))⁻¹ +
          -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) := by
      simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hD0 hj)
      · exact Or.inr (by omega)
    have hDq := (hasDerivAt_zpow (j + 1) _ hor).comp t (hasDerivAt_real_const_add_const_mul_sq (env "d") (env "e") t)
    refine (((hDq.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "d" + env "e" * t ^ 2) ^ j = R
    generalize (env "d" + env "e" * t ^ 2) ^ (j + 1) = R1
    generalize env "a" + env "b" * Real.arsinh (env "c" * t) = A
    field_simp
    ring

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real := rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.4 #23: raising `p` by 1. -/
theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.conditions
      rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.body rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.result
      rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2] with x hba hbb hbbr2 hbbs2
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_complex : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.1.4 #17: splitting into two integrals. -/
theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, hl1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbe0)).const_mul _).fun_mul
    h1).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbbs5u0 (by linear_combination -hbd2 + kk ^ 2 * hbbr52)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  field_simp
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbbr52]
  field_simp
  grind

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.1.4 #15: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.conditions
      rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.result
      rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate,
    rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, he2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) (p + (-1)) :=
    hbw6.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + c ^ 2 * d * t ^ 2) p =
        P.pow d p * P.pow (1 + c ^ 2 * t ^ 2) p := by
    have h := hbb.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2)
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbc.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = P.pow (1 + c ^ 2 * t ^ 2) p /
    (1 + c ^ 2 * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbw60 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbw60)).symm
  have hp3 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W4 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) p = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + c ^ 2 * t ^ 2 = z7 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz7
  grind

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_real : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.1.4 #9: splitting into two integrals. -/
theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions
      rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result
      rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2)
    hbc.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h1).fun_neg)).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbcs40)).const_mul
    _).fun_mul h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42]
  field_simp
  grind

theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real :=
  rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex :=
  rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
theorem Section07_01_04.hasDerivAt_arsinh_const_mul (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

/-- `d + c² d x²` splits as `d (1 + c² x²)` under a power, for `d > 0` or an integer power. -/
theorem Section07_01_04.mul_rpow_one_add_mul_sq_of_pos_or_int {d c x p : ℝ} (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d + c ^ 2 * d * x ^ 2) ^ p = d ^ p * (1 + c ^ 2 * x ^ 2) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring,
      Real.mul_rpow h.le (by positivity)]
  · exact Toolkit.mul_rpow_one_add_mul_sq_of_intCast k

theorem Section07_01_04.rpow_sub_half_eq_mul_inv_sqrt {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_complex : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_real : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction, rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule026XTimesQuadraticBinomialPowerTimesLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.result rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + (c * x) ^ 2 : 𝕜) = 1 + c ^ 2 * x ^ 2 from by ring]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination d * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜)) (r := d ^ k1 * (c ^ 2 * x ^ 2 + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hn2 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hb1 : (1 + c ^ 2 * x ^ 2) ^ (k1 - 1) = (c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹ := by
    rw [show 1 + c ^ 2 * x ^ 2 = (c ^ 2 * x ^ 2 + 1) by ring, hz2]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + c ^ 2 * x ^ 2) 2 * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1)) hn2)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹ * ((c ^ 2 * x ^ 2 + 1) ^ k1 * (c ^ 2 * x ^ 2 + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arcsinh ic H6 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-((c ^ 2 * x ^ 2 + 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + c ^ 2 * x ^ 2) 2 * (c ^ 2 * x ^ 2 + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H6).1) hn2)
  have hn3 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize d ^ k1 = X1 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k1 = X2 at *
  generalize I.root (1 + c ^ 2 * x ^ 2) 2 = X3 at *
  generalize I.fn .arcsinh (c * x) = X4 at *
  generalize eD1 : c ^ 2 * x ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_real : rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.HoldsForAllExponents .real := rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_complex : rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.HoldsForAllExponents .complex := rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end
end OSR.Rubi
