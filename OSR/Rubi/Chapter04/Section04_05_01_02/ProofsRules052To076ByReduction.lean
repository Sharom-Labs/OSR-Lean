module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To085
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.MonomialPower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction with id := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0)), (.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_05_01_02.secant_power_three_two_term_identity (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 3)≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (hb:b≠0) (hs:S≠0) (hinv:J*S=1) :
    ((((((((-2:ℝ)*(d^2))*(-S*f))*(W*(d*J)^1))+((((-2:ℝ)*(d^2))*C)*((N+(-2))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*Q)+(((((-2:ℝ)*(d^2))*C)*(W*(d*J)^1))*((1/(2*Q))*((b*J)*(-f*(C*J))))))*((b*f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))⁻¹)) + ((d^3)*((b*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))⁻¹))*((W*(d*J)^0)*(Q⁻¹)*(((2:ℝ)*a*(N+((-1:ℝ)*(3:ℝ))))+(b*(((2:ℝ)*N)+((-1:ℝ)*(5:ℝ)))*J)+((-1:ℝ)*(2:ℝ)*a*(N+((-1:ℝ)*(2:ℝ)))*(J^2))))=((W*(d*J)^3)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i1 : intValue? (env "n"+(-3:ℝ))=some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have bound : 2 < n := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.body) :
      0<((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*RealFunctions.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i1,i2] at hw
    have nonneg : 0≤((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hN : (2*(env "n") - 3)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i1,i2] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i1,i2] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i1,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "d") H.2.1
    have binD := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(-3)) (fun h => by dsimp; grind)
    rw [show (n+(-3))+1=n+(-2) by omega] at powD
    have D := (((((cosD.const_mul ((-2:ℝ)*((env "d")^2))).mul powD).mul rootD).mul_const (((env "b")*(env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))⁻¹))).add ((slope.const_mul (((env "d")^3)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st2 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) (n+(-3)) (fun h => by grind)
      rw [show (n+(-3))+1=(n+(-2)) by omega] at st2
      have st3 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) (n+(-2)) (fun h => by grind)
      rw [show (n+(-2))+1=(n+(-1)) by omega] at st3
      have st4 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      simp only [st4,st3,st2]
      rw [←en]
      generalize hW : (env "d"*RealFunctions.csc (env "e"+env "f"*t))^(n+(-3)) = W
      have A := Section04_05_01_02.secant_power_three_two_term_identity (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (RealFunctions.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hb H.2.1 (by dsimp [RealFunctions.csc];field_simp [H.2.1])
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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

/-- integration.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "b")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 2),
    .or (.int (.var "m")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.int (.var "m")) (.ge (.int (-1)) (.var "n")),
    .or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n")),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 18664
  description := "RUBI 4.5.1.2 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:55" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#55"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*2)) + -1) : ℝ) = some (m - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*3)) : ℝ) = some (m - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have bound1 : 2 < m := by nextBound guard1
  have guard8 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[8]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard8
  have guard7 := hcs (rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[7]!) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard7
  have nlt : n < 0 := by
    rcases guard7 with h | h
    all_goals first | omega | (norm_cast at h; omega)

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-3)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-2)) = (m + (-3))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-3)) 1 dom0)
  have power0_3 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-3))+(3:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-3)) 3 dom0)
  try simp only [power0_1, power0_3]
  generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-3)) = W0
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "f")) (.int 0)]
  priority := 13711
  description := "RUBI 4.5.1.2 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:75" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#75"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have idx0 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6

  have guard0 := hcs (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at h0
  repeat' casesm* _ ∧ _
  have radicandPos : 0 < env "a"+env "b"*RealFunctions.csc (env "e"+env "f"*t) := by
    by_contra! hn
    have hz := Real.sqrt_eq_zero_of_nonpos hn
    grind -ring
  have rootNZ := ne_of_gt (Real.sqrt_pos.2 radicandPos)
  have rootSq := Real.sq_sqrt radicandPos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6]
  all_goals try solve | grind -ring (splits := 5)
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_05_01_02.secant_sqrt_factors_defined_and_eq {a b d s : ℝ} (hs : s ≠ 0) (hd : d ≠ 0)
    (hp : 0 ≤ d*(1/s)) (hq : a+b*(1/s) ≠ 0) :
    0 ≤ d*s ∧ b+a*s ≠ 0 ∧
    Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| ∧
    |d| *d⁻¹*(Real.sqrt (d*s)*(b+a*s)⁻¹) = Real.sqrt (d*(1/s))*(a+b*(1/s))⁻¹ := by
  have hsquare : d*s = (d*(1/s))*s^2 := by field_simp
  have hpos : 0 ≤ d*s := hsquare ▸ mul_nonneg hp (sq_nonneg s)
  have hden : b+a*s = (a+b*(1/s))*s := by field_simp; ring
  have hn : b+a*s ≠ 0 := hden ▸ mul_ne_zero hq hs
  have hroot : Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| := by
    rw [← Real.sqrt_mul hpos, show d*s*(d*(1/s))=d^2 by field_simp, Real.sqrt_sq_eq_abs]
  refine ⟨hpos,hn,hroot,?_⟩
  rw [← hroot, hden]
  field_simp
  rw [Real.sq_sqrt hpos]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13570
  description := "RUBI 4.5.1.2 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:62" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#62"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.conditions
    rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.body rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.result rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.integrals
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd := hcs (rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate])
  norm_num [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  let S (v : ℝ) := Real.sin (env "e"+env "f"*v)
  have hw : ∀ᶠ v in 𝓝 t, S v ≠ 0 ∧ 0 ≤ env "d"*(1/S v) ∧ env "a"+env "b"*(1/S v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, RealFunctions.csc, S, i2, im, one_div] at hv ⊢
    tauto
  have facts := hw.mono fun v h => Section04_05_01_02.secant_sqrt_factors_defined_and_eq h.1 hd h.2.1 h.2.2
  constructor
  · intro i hi
    simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate] at hi
    subst i
    filter_upwards [facts] with v hv
    simpa [Defined, eval, FieldInterpretation.real, S, i2, im] using And.intro hv.1 hv.2.1
  · intro Φ hΦ
    constructor
    · filter_upwards [hw,facts] with v hw' hv
      simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, RealFunctions.csc, i2, im, one_div, S] at *
      tauto
    · have hI := hΦ ("I1",(rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.integrals[0]!).2) (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate])
      simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, im] at hI
      have he := hI.const_mul (|env "d"| *(env "d")⁻¹)
      apply (he.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [facts] with v hv
        simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, RealFunctions.csc, im, ← hv.2.2.1, S]
      · simpa [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, RealFunctions.csc, S, i2, im] using facts.self_of_nhds.2.2.2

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13763
  description := "RUBI 4.5.1.2 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:52" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#52"

/-- integration.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13569
  description := "RUBI 4.5.1.2 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:53" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#53"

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

theorem rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.conditions rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.result rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul ((-1 : ℝ))).add (hΦ2.const_mul (1)))
    convert hD using 1
    · funext v
      simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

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

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.conditions rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  have hs0 := (hD t hF.self_of_nhds).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc, (hD w hw).1]
      exact (hD w hw).2
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, (hD w hw).1]
      exact fun h => (hD w hw).2 (by omega)
  · filter_upwards with w
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((Real.sin (env "e" + env "f" * t))⁻¹ *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result) =
        fun w => -(env "a" * (env "b")⁻¹) * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m := by
      simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.conditions rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body
    rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl3] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl3] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate])
  have hn2_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, ivl3, RealFunctions.csc] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, ivl3, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm1, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn0 hn2_0 hn2_1 hn2_2 ⊢
    try tauto
  · simp only [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        (((env "a" * env "b") * (env "m" + 1)) +
        (((-1) * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))) *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm1, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.result) =
            fun w => (((((-1) * (env "a") ^ 2) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            (1 * (((env "b" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 3 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) := by
      simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, eval, FieldInterpretation.real, hkm, ivl3, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        (env "a") ^ 2))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdzm (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m, e1m]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^4*env "f"*Pm*S^2 + env "a"^3*env "b"*env "f"*Pm*S*((m : ℤ) : ℝ) +
          3*env "a"^3*env "b"*env "f"*Pm*S + env "a"^2*env "b"^2*env "f"*Pm*((m : ℤ) : ℝ) +
          2*env "a"^2*env "b"^2*env "f"*Pm) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus

/-- `rubi4512r57` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #57: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hl1, ho1, ho2, hi1, hi2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-1)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-1)) = W2 at *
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
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r58` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 1),
    .gt (.int 2) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #58: raising `m` by 1 and lowering `n` by 2. -/
theorem rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hl1, hl2, ho1, hi1, hi2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W2 at *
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
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r60` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "n"),
    .gt (.int 0) (.var "n")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #60: raising `n` by 1. -/
theorem rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, ho2, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + 1) = P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n
    * (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + 1) = W2 at *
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
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r61` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #61: raising `m` by 1. -/
theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hl1, hi1, hi2, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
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
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #56: lowering `m` by 3. -/
theorem rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.conditions
      rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.body
        rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.result
      rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn3, hn2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-3)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-3)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-3)) = W2 at *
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

theorem rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule057PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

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

omit [CharZero 𝕜] in
/-- 4.5.1.2 #52: splitting into two integrals. -/
theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.conditions
      rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body
      rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #53: raising `m` by 1. -/
theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb20
  grind

theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #54: rewriting as another integral. -/
theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.1.2 #55 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.conditions ++ []) rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.result
      rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction] at hc h0
  clear hF h
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.Holds .real :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_real

theorem rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_complex_integer_exponents : rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction.Holds .complex :=
  rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction_holds_complex

end

/-- 4.5.1.2 #55: lowering `m` by 3 and raising `n` by 1. -/
theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
      rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, Toolkit.pow_add_neg_three K _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hg1 hb20 hb40
  grind

theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #75: lowering `n` by 3. -/
theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hl, -, hf, hb⟩ := hcs
  have hn := (ord2.2.1 _ hl).2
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
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((((Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      hRt).mul_const _ |>.neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, Toolkit.pow_add_neg_three K _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  have hs0 := cscne _ hb2.self_of_nhds
  have hsq := trig.2.2 (e + f * t)
  simp only [cot, tri.2.2.1] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = R at *
  generalize I.sin (e + f * t) = s at *
  generalize I.cos (e + f * t) = c at *
  obtain rfl : a = R ^ 2 - b * s⁻¹ := by
    rw [hR]
    ring
  clear hR hRd hRt hb1 hb2 hb3 hr hr1 hcs' hco
  generalize hw : 2 * n + -3 = w at *
  field_simp
  subst hw
  have h3 : P.pow d 3 = d ^ 3 := by simpa using K.pow_int d 3
  rw [h3]
  linear_combination V * d ^ 3 * (2 * s * (n + -2) * R ^ 2 + b) * hsq

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Toolkit.real_linear_exponents_ne_zero_of_order Toolkit.real_sin_ne_zero_of_csc_defined Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_linear_exponents_ne_zero_of_order Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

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

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.conditions rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.body rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.result rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x)) ^ 2) 2 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x))) 1 (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, Or.inr hp2.1⟩, ⟨H8, Or.inr hp2.1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_real : rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, Ho1, -, -, -, -, -, Ho2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 3)⁻¹) 1 (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 4)⁻¹) 1 (-4) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn4 : b * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show b * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * b * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H4)) (hn2)) (hn3)
  have hn5 : b * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show b * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * b * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (hn2)) (hn3)
  refine ⟨⟨⟨⟨H9, hp1.1⟩, H9, hp2.1⟩, H9, H9⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, hp1.1⟩,
      H9, hp2.1⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * a ^ 2 * (a * n - 2 * a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n - b * I.fn .csc (e + f * x))) / (b * (m + 1) * I.fn .csc (e + f * x) ^ 3 *
      (a - b) * (a + b))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := rubi04_05_01_02Rule060PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.conditions rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.body rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.result rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 3)⁻¹) 1 (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 4)⁻¹) 1 (-4) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n - 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b * f * (n + -1 * 2) ≠ 0 := by
    rw [show b * f * (n + -1 * 2) = (n - 2) * b * f by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H3)
  have hn3 : b * (n + -1 * 2) ≠ 0 := by
    rw [show b * (n + -1 * 2) = (n - 2) * b by ring]
    exact mul_ne_zero (hn1) (H5)
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H8⟩, H8, H9⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hp1.1⟩,
      hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n) / (b * I.fn .csc (e + f * x) ^ 3))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hn4 : n + -1 * 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : n + -1 * 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.conditions rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.body rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.result rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn2 : a * f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * f * ((k1 : 𝕜) / 2) = (a * f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H3)) (hn1)) (by norm_num)
  have hn3 : a * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * d * ((k1 : 𝕜) / 2) = (a * d * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (hn1)) (by norm_num)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H9⟩, H8, H8⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, hn2⟩,
      hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((k1 : 𝕜) + 2))) /
      (a * (k1 : 𝕜))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H4 hn3
      (L.fn.csc_ne _ H6)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn8 : f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * f by (field_simp <;> ring)]
    exact mul_ne_zero (hn7) (H4)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨⟨H8, hp3.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨H8, H7⟩, H8, hp1.1⟩, hn8⟩,
      hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.cos
      (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a *
      (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2) / (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x))) (L.fn.sin_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - b * I.fn .csc (e + f * x))) / (((k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cos_sq_eq_one_sub_inv_csc_sq (e + f * x)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.fn .csc
      (e + f * x) ^ 2 + a * (k1 : 𝕜) - 4 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x)))) / (((k1 : 𝕜) - 1) * I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.fn .csc (e + f * x) ^ 2 * (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.sin (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
    rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H4 hn3
      (L.fn.csc_ne _ H6)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn8 : f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) = (f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H4) (hn7)) (by norm_num)
  have hn9 : 2 * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) / 2) = d * (k1 : 𝕜) by (field_simp <;> ring)]
    exact mul_ne_zero (H5) (hn7)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _
      (L.fn.csc_ne _ H6)), H8, H7⟩, H8, H9⟩, hn8⟩, hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H6)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) + 3 * b * I.fn .csc (e + f * x)))) / ((k1 : 𝕜) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a * I.fn .csc (e + f * x) * (k1 : 𝕜) + 2 * a * I.fn .csc
      (e + f * x) + b * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * b * I.fn .csc
      (e + f * x) ^ 2 - b))) / ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
    rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.conditions rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.body
        rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.result rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H2 hn3
      (L.fn.csc_ne _ H5)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨H6, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨H6, H7⟩, mul_ne_zero (H3) (H2)⟩, mul_ne_zero
      (by norm_num) (H3)⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * I.cos (e + f * x) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2) / (2 * a * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((I.root (a + b * I.fn .csc (e + f * x)) 2) / a) (L.fn.sin_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((b * I.fn .csc (e + f * x) ^ 2 * I.root (a + b * I.fn .csc
      (e + f * x)) 2) / (2 * a * (a + b * I.fn .csc (e + f * x)))) (L.fn.cos_sq_eq_one_sub_inv_csc_sq (e + f * x)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((2 * a + b * I.fn .csc (e + f * x) ^ 3 + b * I.fn .csc (e + f * x)) /
      (2 * a * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize I.fn .cot (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_real : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_complex : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.conditions rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.body rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.result rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x))) 1 H2
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hc1 : PowerHasValue P (d ^ 2) 2⁻¹ _ := (PowerHasValue.of (Mo.sq 2⁻¹ (u := d) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (d * I.sin (e + f * x)) 2⁻¹ _ := (Mo.mul (Mo.inv (PowerHasValue.of
      (L.root_pow _ 2⁻¹ hr1 (L.pow.ne_zero _ _ H2)))) hc1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1); simp only
        [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hr2 : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hm1.1 (by norm_num)
  have hn4 : d * I.sin (e + f * x) ≠ 0 := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring]
    exact mul_ne_zero (hn1) ((L.fn.csc_ne _ H1))
  have hn5 : I.root (d * I.sin (e + f * x)) 2 * (b + a * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (d * I.sin (e + f * x)) 2 * (b + a * I.sin (e + f * x)) = I.root (d * I.sin
        (e + f * x)) 2 * (a * I.sin (e + f * x) + b) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 hn4)) ((fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b)
        (u := e + f * x) (L.fn.csc_ne _ H1) H4) (by linear_combination h)))
  refine ⟨⟨hr2, hn5⟩, ⟨⟨hr2, H3, hr1⟩, fun _ => hn4, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl, fun _ =>
      (L.pow.ne_zero _ _ H2)⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(d * f * ψ * I.root (d * I.fn .csc (e + f * x)) 2 * I.root (d * I.sin
      (e + f * x)) 2)) / 2) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * d * I.root (d * I.fn .csc (e + f * x)) 2 *
      (a ^ 2 * I.cos (e + f * x) * f * I.sin (e + f * x) * ψ * I.root (d * I.sin
      (e + f * x)) 2 + a * b * I.cos (e + f * x) * I.fn .csc (e + f * x) * f * I.sin
      (e + f * x) * ψ * I.root (d * I.sin (e + f * x)) 2 + a * b * I.cos
      (e + f * x) * f * ψ * I.root (d * I.sin (e + f * x)) 2 + 2 * a * I.sin
      (e + f * x) + b ^ 2 * I.cos (e + f * x) * I.fn .csc (e + f * x) * f * ψ * I.root (d * I.sin
      (e + f * x)) 2))) / (2 * I.sin (e + f * x) * (a + b * I.fn .csc (e + f * x)) * (a * I.sin
      (e + f * x) + b))) (L.fn.sin_csc (e + f * x)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hx3 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr2 hn4)
  have hn6 : b + a * I.sin (e + f * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := e + f * x)
      (L.fn.csc_ne _ H1) H4) (by linear_combination h)) (by linear_combination h)
  rw [show a * I.sin (e + f * x) + b = b + a * I.sin (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize I.root (d * X3) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : b + a * X3 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_real : rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.HoldsForAllExponents .real := rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_of_laws InterpretationLaws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate : CalculusRule := { rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting with
  id := rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting.id ++ "Nondegenerate"
  conditions := [.gt (.var "d") (.int 0)] }

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate.conditions rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate.body
        rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate.result rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate, rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have Hg1 := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x))) 1 H2
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hc1 : PowerHasValue P (d) 2⁻¹ _ := Mo.powerHasValue_const_mul_sq (.inr Hg1) (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow ((L.root_of_pos _ Hg1).2)
  have hn2 : a * I.sin (e + f * x) + b ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := e + f * x)
      (L.fn.csc_ne _ H1) hn1) (by linear_combination h)) (by linear_combination h)
  have hm1 : PowerHasValue P (b + a * I.sin (e + f * x)) 2⁻¹ _ := (Mo.mul (Mo.inv (PowerHasValue.of
      (L.root_pow _ 2⁻¹ hr1 (L.pow.ne_zero _ _ H2)))) (Mo.mul (PowerHasValue.of
      (L.root_pow _ 2⁻¹ H4 hn1)) hc1)).congr (by
      have hz0 : a * I.sin (e + f * x) + b ≠ 0 := hn2; have hz1 : d ≠ 0 :=
        (L.root_of_pos _ Hg1).2; have hz2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1); simp only
        [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hr2 : I.rootDefined (b + a * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hm1.1 (by norm_num)
  have hn3 : b + a * I.sin (e + f * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := e + f * x)
      (L.fn.csc_ne _ H1) hn1) (by linear_combination h)) (by linear_combination h)
  have hn4 : I.sin (e + f * x) * I.root (b + a * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (b + a * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root
        (b + a * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.fn.csc_ne _ H1)) ((L.root_ne_zero hr2 hn3))
  refine ⟨⟨hr2, hn4⟩, ⟨⟨⟨⟨H3, hr1⟩, hr2⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl,
      fun _ => (L.pow.ne_zero _ _ H2)⟩, fun _ => hn3⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl,
      fun _ => hn1⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(a * d * f * ψ * I.root (b + a * I.sin (e + f * x)) 2 * I.root
      (d * I.fn .csc (e + f * x)) 2)) / (2 * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * d * I.root (d * I.fn .csc (e + f * x)) 2 *
      (a ^ 2 * I.cos (e + f * x) * f * I.sin (e + f * x) * ψ * I.root (b + a * I.sin
      (e + f * x)) 2 + 2 * a ^ 2 * I.sin (e + f * x) + 2 * a * b * I.fn .csc (e + f * x) * I.sin
      (e + f * x) + 2 * a * b + 2 * b ^ 2 * I.fn .csc (e + f * x)))) / (2 * I.sin
      (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) *
      (a * I.sin (e + f * x) + b))) (L.fn.sin_csc (e + f * x)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx2 : d ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx3 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hx4 : I.root (b + a * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr2 hn3)
  rw [show a * I.sin (e + f * x) + b = b + a * I.sin (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize I.sin (e + f * x) = X5 at *
  generalize I.root (b + a * X5) 2 = X6 at *
  generalize I.cos (e + f * x) = X7 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate_holds_real : rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule074CscToThreeHalvesOverSqrtOfLinearInCscRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction_holds_real_integer_exponents : rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.or (.int (.var "m")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.or (.gt (.int (-1)) (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.or (.gt (.int (-1)) (.var "n")) (.ge (.int (-1)) (.var "n"))) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule058PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule059PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule061PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting, rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate]) (by simp)
    rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "f")) (.int 0))]
    (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy, rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_cosecant_root_split {A B s : ℝ} (hA : 0 ≤ A) (h : B = A * s) :
    √|B| = √A * √|s| := by
  rw [h, abs_mul, abs_of_nonneg hA, Real.sqrt_mul hA]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting with
    id := "integration.rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.int (-1))) (.var "osrIntegral1")
    integrals := [("osrIntegral1", (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2)))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm_holds_real : rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.1.2 hB
  have hD : d = (d * s⁻¹) * s := by field_simp
  have hE := real_cosecant_root_split hF.2.1.2 hD
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hd : √|d| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc.2.2.2.2)).ne'
  refine ⟨abs_nonneg _, ⟨abs_nonneg _, hd⟩, ?_⟩
  rw [hC, hE]
  field_simp [hF.2.2]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.var "osrIntegral1")
    integrals := [("osrIntegral1", (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2)) (.int (-1))))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.2.1.2 hB
  have hD : d = (d * s⁻¹) * s := by field_simp
  have hE := real_cosecant_root_split hF.1.2 hD
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hbn : √|b + a * s| ≠ 0 := by rw [hC]; exact mul_ne_zero hF.2.2 hs'
  refine ⟨⟨abs_nonneg _, fun _ => hbn⟩, abs_nonneg _, ?_⟩
  rw [hC, hE]
  field_simp [hF.2.2]

/-- Cosecant root rewriting on the domain of the new complex root. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting with
    id := "integration.rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant root rewriting off the new radicand's branch cut" }

/-- No additional heads are needed. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.conditions rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.conditions F' rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.result rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hd : d ≠ 0 := by tauto
  have hsin := L.fn.csc_ne _ hF.1.1
  have hcsc : (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hsin
  have hderiv := FunctionHasDerivativeAt.csc L.fn hF.1.1 rfl
  have hbn := L.pow.ne_zero _ _ hz
  have hB := L.root_of_half _ _ 1 hz (by norm_num)
  have hbr := L.root_ne_zero hB hbn
  have han : a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    exact mul_ne_zero hbn (inv_ne_zero hsin)
  refine ⟨hB, ⟨⟨⟨hF.1.1, han, hderiv⟩, hF.1.2⟩, ⟨⟨hd, hF.1.1, hcsc, hderiv⟩, hF.2.1.2⟩, hbn, hB⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (e + f * x) = C
    generalize hW : b + a * s = W at hbn ⊢
    field_simp
    rw [← hW]
    ring
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (b + a * (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x)) 2 = B at hbr ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (d * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x)) 2 = D at hF ⊢
    have hD := hF.2.2
    field_simp

theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts]))

/-- Cosecant root rewriting on the domain of the new complex root. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant root rewriting off the new radicand's branch cut" }

/-- No additional heads are needed. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.conditions rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.conditions F' rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.result rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hd : d ≠ 0 := by tauto
  have hsin := L.fn.csc_ne _ hF.1.1
  have hcsc : (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hsin
  have hderiv := FunctionHasDerivativeAt.csc L.fn hF.1.1 rfl
  have hbn := L.pow.ne_zero _ _ hz
  have hB := L.root_of_half _ _ 1 hz (by norm_num)
  have hbr := L.root_ne_zero hB hbn
  have han : a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    exact mul_ne_zero hbn (inv_ne_zero hsin)
  refine ⟨⟨hB, hbr⟩, ⟨⟨⟨⟨hd, hF.1.1, hcsc, hderiv⟩, hF.1.2⟩, hbn, hB⟩, ⟨hF.1.1, han, hderiv⟩, hF.2.1.2⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (e + f * x) = C
    generalize hW : b + a * s = W at hbn ⊢
    field_simp
    rw [← hW]
    ring
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (b + a * (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x)) 2 = B at hbr ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x)) 2 = A at hF ⊢
    have hA := hF.2.2
    field_simp

theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]))

end OSR.Rubi
