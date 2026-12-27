module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Sine
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19675
  description := "RUBI 4.1.2.1 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:49" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#49"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  let Q := linearInSineValue c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹*(Real.sqrt (linearInSineValue a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.2.1
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := hasDerivAt_cosine_over_two_sqrts_linear_in_sine (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : bTimesCosineOverSqrtOfLinearInSineValue a b (e+f*x)*(Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [bTimesCosineOverSqrtOfLinearInSineValue,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := 2*b^2+(b*d+ -(a*c))*u^2
  have idH : H U*b*T^2 = a*S^2*B := by
    change (2*b^2-(a*c-b*d)*U^2)*b*T^2 = a*S^2*B at h2
    dsimp only [H]
    linarith only [h2]
  have hn : H U≠0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at idH
    exact (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ sn)) Bn) idH.symm
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF,hu,_,derivative,?_⟩
  change T⁻¹*S⁻¹ = -(2*a*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  field_simp [g3,bn,sn,tn,hn]
  clear * - idH
  grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction with id := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_01_02_01.hasDerivAt_real_inv_duplicate {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_01_02_01.sine_power_raising_identity (a b c d f N S C Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(N+1)≠0) (hsq:Q^2=(a+b*S)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hcd:c^2-d^2≠0) :
    (((((((-1:ℝ)*d)*(-S*f))*(W*(c+d*S)^1))+((((-1:ℝ)*d)*C)*((N+(1))*(W*(c+d*S)^0)*(d*(C*f)))))*((f*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2)))*Q)⁻¹))+(((((-1:ℝ)*d)*C)*(W*(c+d*S)^1))*(-(((f*(N+(1:ℝ)))*((c^2)+((-1:ℝ)*(d^2))))*((1/(2*Q))*(b*(C*f))))*((f*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2)))*Q)⁻¹)^2))) - ((1:ℝ)*(((2:ℝ)*b*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2))))⁻¹))*((W*(c+d*S)^1)*((a*d)+((-1:ℝ)*(2:ℝ)*b*c*(N+(1:ℝ)))+(b*d*(((2:ℝ)*N)+(3:ℝ))*S))*(Q⁻¹))=((W*(c+d*S)^0)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g2
  have g3 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[3]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g3
  have bound : n < -1 := by rw [en] at g3;exact_mod_cast g3
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.body) :
      0<((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) ∧ (n<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : ((env "n")+1)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := (phase.sin.const_mul (env "d")).const_add (env "c")
    have binD := (phase.sin.const_mul (env "b")).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(0)) (fun h => by dsimp; grind)
    rw [show (n+(0))+1=n+(1) by omega] at powD
    have denNZ : ((env "f")*((env "n")+(1:ℝ))*(((env "c")^2)+((-1:ℝ)*((env "d")^2)))*(Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cosD.const_mul ((-1:ℝ)*(env "d"))).mul powD).mul (Section04_01_02_01.hasDerivAt_real_inv_duplicate (rootD.const_mul (((env "f")*((env "n")+(1:ℝ)))*(((env "c")^2)+((-1:ℝ)*((env "d")^2))))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "b")*((env "n")+(1:ℝ))*(((env "c")^2)+((-1:ℝ)*((env "d")^2))))⁻¹))).neg)
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st5 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5]
      rw [←en]
      generalize hW : (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^n = W
      have A := Section04_01_02_01.sine_power_raising_identity (env "a") (env "b") (env "c") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb (by simpa [sub_eq_add_neg] using g2)
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[2]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #46: raising `n` by 1. -/
theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.2 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬n + 1 = 0 := hl.2.1
  have hg : ∀ᶠ x in 𝓝 t, ((¬f = 0 ∧ ¬n + 1 = 0) ∧ ¬c ^ 2 + -d ^ 2 = 0) ∧
      ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution, rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents
