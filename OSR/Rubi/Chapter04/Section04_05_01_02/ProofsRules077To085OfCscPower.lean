module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.Secant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction : CalculusRule := { rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReductionCopy with
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression
    0)), (.gt (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.integerExpression 3) (Toolkit.variableExpression "n")), (.ne (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.productExpression
    (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 1))) (Toolkit.integerExpression 0)), (.or (Condition.int (Toolkit.variableExpression "m")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")))), (.or (Condition.int (Toolkit.variableExpression "m"))
    (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    assignmentWithIntegralValues, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have q0 : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ (n<0 → env "d"≠0) ∧ (m<0 → env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹ ≠ 0) := by
    norm_num [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,RealFunctions.sec,RealFunctions.csc] at hv
    tauto
  have bin (v:ℝ) (hsn:Real.sin (env "e"+env "f"*v) ≠ 0) : env "b"+env "a"*Real.sin (env "e"+env "f"*v)=(env "a"+env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)*Real.sin (env "e"+env "f"*v) := by
    field_simp [hsn]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    change Defined .real (Function.update env "x" v) _
    have pp := point v hv
    have B := bin v pp.1
    norm_num [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    rw [B]
    have hp := zpow_ne_zero (m+n) pp.1
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    tauto
  · have slope := slopes _ (show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.integrals[0]! ∈ rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.integrals by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting])
    norm_num [show rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.x="x" by rfl,rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,RealFunctions.sec,RealFunctions.csc] at slope ⊢
    apply ((slope.const_mul ((env "d")^n)).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      have H := (point v hv).1
      simp only [mul_zpow,inv_zpow]
      field_simp [zpow_ne_zero _ H]
    · have H := (point t source.self_of_nhds).1
      rw [bin t H]
      simp only [mul_zpow, inv_zpow,zpow_add₀ H,mul_inv_rev]
      field_simp [zpow_ne_zero _ H]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction with id := rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0)), (.ne (.var "a") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_05_01_02.secant_power_zero_reduction_identity (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:N≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (ha:a≠0) (hd:d≠0) (hs:S≠0) (hinv:J*S=1) :
    ((((((-S*f)*(W*(d*J)^1))+(C*((N+(1))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*Q)+((C*(W*(d*J)^1))*((1/(2*Q))*((b*J)*(-f*(C*J))))))*((a*d*f*N)⁻¹)) + ((1:ℝ)*(((2:ℝ)*a*d*N)⁻¹))*((W*(d*J)^1)*(Q⁻¹)*(((-1:ℝ)*b*(((2:ℝ)*N)+(1:ℝ)))+((2:ℝ)*a*(N+(1:ℝ))*J)+(b*(((2:ℝ)*N)+(3:ℝ))*(J^2))))=((W*(d*J)^0)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have bound : n < -1 := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have ha := gs _ (show (.ne (.var "a") (.int 0)) ∈ rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at ha
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.body) :
      0<((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*RealFunctions.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hd : env "d"≠0 := (mul_ne_zero_iff.mp (H.2.2 (by omega))).1
  have hN : (env "n")≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "d") H.2.1
    have binD := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(0)) (fun h => by dsimp; grind)
    rw [show (n+(0))+1=n+(1) by omega] at powD
    have D := ((((cosD.mul powD).mul rootD).mul_const (((env "a")*(env "d")*(env "f")*(env "n"))⁻¹))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "a")*(env "d")*(env "n"))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st5 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5]
      rw [←en]
      generalize hW : (env "d"*RealFunctions.csc (env "e"+env "f"*t))^n = W
      have A := Section04_05_01_02.secant_power_zero_reduction_identity (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (RealFunctions.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) ha hd H.2.1 (by dsimp [RealFunctions.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open Calculus

def rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction : CalculusRule := { rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReductionCopy with
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression
    (-1))), (.gt (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 1)), (.gt (Toolkit.integerExpression 3) (Toolkit.variableExpression "n")), (.ne (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n"))
    (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 1))) (Toolkit.integerExpression 0)), (.or (Condition.int (Toolkit.variableExpression "n")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")))), (.or (Condition.int (Toolkit.variableExpression
    "n")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.intValue_five _root_.OSR.Toolkit.intValue_six _root_.OSR.Toolkit.intValue_seven _root_.OSR.Toolkit.intValue_eight _root_.OSR.Toolkit.intValue_nine _root_.OSR.Toolkit.intValue_ten _root_.OSR.Toolkit.intValue_eleven _root_.OSR.Toolkit.intValue_twelve _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #84: rewriting as the same integral. -/
theorem rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.conditions
      rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.body rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.result
      rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated_holds_real : rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated_holds_complex : rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule085PowerOfLinearInCscTimesCscPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #79: lowering `n` by 3. -/
theorem rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.conditions
      rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.body
        rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.result
      rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn4, hn2, hn3⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-3)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-3)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-3)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule080PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #82: splitting into two integrals. -/
theorem rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.conditions
      rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.body rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.result
      rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * sn1⁻¹ = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion_holds_real : rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion_holds_complex : rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule083ThreeHalvesPowerOfLinearInCscOverSqrtCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #78: raising `n` by 1. -/
theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hl, -, hf, ha⟩ := hcs
  have hn := (ord.2 _ hl).1
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn .csc (e + f * v))
    hb1p.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsc := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  have hR2 : b = (R ^ 2 - a) * s := by
    rw [hR]
    field_simp
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + 3 = w at *
  field_simp
  subst hw
  grind

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

/-- 4.5.1.2 #84 fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand is a
  constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting_not_holds_real :
    ¬rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.body := by
    simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    have hc : RealFunctions.csc (-1) < 0 := by
      simp only [RealFunctions.csc, Real.sin_neg]
      rw [div_neg, neg_lt_zero]
      positivity
    exact ⟨⟨hs1.ne', Or.inl hc⟩, hs1.ne'⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, Function.update]
    at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · linarith
  · exact Toolkit.real_half_ne_intCast k hk

/-- 4.5.1.2 #84 over `ℂ` fails: at `a = 1`, `b = f = m = 0`, `d = e = -1`, `n = 1/2` the integrand
  is a constant, but the
integral contains the square root of the negative number `sin (-1)`. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting_not_holds_complex :
    ¬rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "d" ∨ s = "e" then -1 else
    if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hcs : ∀ c ∈ rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2
      (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.body := by
    simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    have h1 : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    have hc : -ComplexFunctions.csc (-1) = (((Real.sin 1)⁻¹ : ℝ) : ℂ) := by
      simp only [ComplexFunctions.csc, Complex.sin_neg, h1]
      push_cast
      rw [div_neg, neg_neg, one_div]
    have h2 : Complex.sin 1 ≠ 0 := by rw [h1]; exact_mod_cast hs1.ne'
    refine ⟨⟨h2, Or.inl ?_⟩, h2⟩
    rw [hc]
    exact Complex.ofReal_mem_slitPlane.2 (inv_pos.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hI
  rcases hI with ⟨-, h | ⟨-, k, hk⟩, -⟩
  · have h1 : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.ofReal_mem_slitPlane] at h
    linarith
  · exact Toolkit.complex_half_ne_intCast k hk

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn3 : f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) = (f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H4) (hn2)) (by norm_num)
  have hn4 : 2 * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) / 2) = d * (k1 : 𝕜) by (field_simp <;> ring)]
    exact mul_ne_zero (H5) (hn2)
  refine ⟨⟨⟨⟨H8, hp3.1⟩, ⟨H8, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, H8, H8⟩,
      ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hr1⟩, H8, H9⟩, hn3⟩, hn4⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * a * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) + 3 * b * I.fn .csc (e + f * x)))) / ((k1 : 𝕜) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a ^ 2 * I.fn .csc (e + f * x) * (k1 : 𝕜) + 2 * a ^ 2 * I.fn .csc
      (e + f * x) + a * b * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * a * b * I.fn .csc
      (e + f * x) ^ 2 + a * b * (k1 : 𝕜) - a * b + b ^ 2 * I.fn .csc (e + f * x) * (k1 : 𝕜)))) /
      ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule079ThreeHalvesPowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.conditions rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.body rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.result rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  obtain ⟨H1, H2, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8, H9⟩, H10⟩ := hF
  have hn2 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn4 (L.fn.csc_ne _ H6)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H8, H7⟩, ⟨H8, H9⟩, (L.root_ne_zero H9 (mul_ne_zero (H5) ((L.fn.csc_ne_zero H6))))⟩, ⟨H8, H9⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn6)⟩, ⟨H2, mul_ne_zero (H2) (H5)⟩, ?_⟩
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : I.root (d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 (mul_ne_zero (H5) ((L.fn.csc_ne_zero H6))))
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  field_simp
  ring

theorem rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion_holds_real : rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.HoldsForAllExponents .real := rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion_holds_complex : rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule077OneOverProductOfSqrtOfLinearInCscAndSqrtCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
