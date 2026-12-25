module

public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To085
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.IntegerExponents
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction with id := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

def rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction with id := rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int 0) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_05_01_02.hasDerivAt_real_inv {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_05_01_02.secant_power_three_lowering_identity (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 3)≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hs:S≠0) (hinv:J*S=1) :
    (((((((-2:ℝ)*(d^2))*(-f/S^2))*(W*(d*J)^1))+((((-2:ℝ)*(d^2))*(C*J))*((N+(-2))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ)))*Q)⁻¹))+(((((-2:ℝ)*(d^2))*(C*J))*(W*(d*J)^1))*(-((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))*((1/(2*Q))*((b*J)*(-f*(C*J)))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ)))*Q)⁻¹)^2))) + ((d^2)*((b*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))⁻¹))*((W*(d*J)^1)*(((2:ℝ)*b*(N+((-1:ℝ)*(2:ℝ))))+((-1:ℝ)*a*J))*(Q⁻¹))=((W*(d*J)^3)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have bound : 2 < n := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.body) :
      0<((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*RealFunctions.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2] at hw
    have nonneg : 0≤((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : (2*(env "n") - 3)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cotD := Toolkit.hasDerivAt_real_cot_comp phase H.2.1
    have varD := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "d") H.2.1
    have binD := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(-3)) (fun h => by dsimp; grind)
    rw [show (n+(-3))+1=n+(-2) by omega] at powD
    have denNZ : ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ)))*(Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cotD.const_mul ((-2:ℝ)*((env "d")^2))).mul powD).mul (Section04_05_01_02.hasDerivAt_real_inv (rootD.const_mul ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))) denNZ))).add ((slope.const_mul (((env "d")^2)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))⁻¹))))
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
      have A := Section04_05_01_02.secant_power_three_lowering_identity (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (RealFunctions.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb H.2.1 (by dsimp [RealFunctions.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_05_01_02.hasDerivAt_real_inv_duplicate {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_05_01_02.secant_power_one_reduction_identity (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:N≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hd:d≠0) (hs:S≠0) (hinv:J*S=1) :
    (((((-f/S^2)*(W*(d*J)^1))+((C*J)*((N+(0))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*((f*N*Q)⁻¹))+(((C*J)*(W*(d*J)^1))*(-((f*N)*((1/(2*Q))*((b*J)*(-f*(C*J)))))*((f*N*Q)⁻¹)^2))) + ((1:ℝ)*(((2:ℝ)*b*d*N)⁻¹))*((W*(d*J)^2)*(a+(b*(((2:ℝ)*N)+(1:ℝ))*J))*(Q⁻¹))=((W*(d*J)^1)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have bound : n < 0 := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.body) :
      0<((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*RealFunctions.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hd : env "d"≠0 := (mul_ne_zero_iff.mp (H.2.2 (by omega))).1
  have hN : (env "n")≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate,rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cotD := Toolkit.hasDerivAt_real_cot_comp phase H.2.1
    have varD := Toolkit.hasDerivAt_const_mul_csc_comp phase (env "d") H.2.1
    have binD := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n+(0) by omega] at powD
    simp only [add_zero] at powD
    have denNZ : ((env "f")*(env "n")*(Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := (((cotD.mul powD).mul (Section04_05_01_02.hasDerivAt_real_inv_duplicate (rootD.const_mul ((env "f")*(env "n"))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "b")*(env "d")*(env "n"))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st4 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      have st5 := Toolkit.zpow_succ_eq_mul (env "d"*RealFunctions.csc (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5,st4]
      rw [←en]
      generalize hW : (env "d"*RealFunctions.csc (env "e"+env "f"*t))^(n+(-1)) = W
      have A := Section04_05_01_02.secant_power_one_reduction_identity (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (RealFunctions.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(RealFunctions.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb hd H.2.1 (by dsimp [RealFunctions.csc];field_simp [H.2.1])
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule046CscOverLinearInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13762
  description := "RUBI 4.5.1.2 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#45"

/-- integration.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13361
  description := "RUBI 4.5.1.2 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:49" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#49"

/-- integration.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.int 2))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13516
  description := "RUBI 4.5.1.2 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:50" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#50"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.conditions rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body
    rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.result rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h
    obtain ⟨hsw, hne⟩ := h
    refine ⟨hsw, ?_⟩
    intro h0
    apply hne
    field_simp
    field_simp at h0
    linear_combination h0
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb] using (hD w hw).2
  · filter_upwards with w
    simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body =
        (Real.sin (env "e" + env "f" * t))⁻¹ *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    have hq1 : env "b" + env "a" * S ≠ 0 := by
      intro h0; apply hq0; field_simp; linear_combination h0
    rw [show 1 + env "a" * (env "b")⁻¹ * S = (env "b" + env "a" * S) / env "b" by
      field_simp]
    rw [show env "a" + env "b" * S⁻¹ = (env "b" + env "a" * S) / S by field_simp; ring]
    generalize hE : env "b" + env "a" * S = D at hq1 ⊢
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate])
  have hn2_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        RealFunctions.csc] at h hn0 hn2_0 hn2_1 ⊢
    tauto
  · simp only [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        ((env "b" * (env "m" + 1)) +
        ((((-1) * env "a") * (env "m" + 2)) * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.result) =
            fun w => (((env "a" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((-1) * (((env "m" + 1) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) := by
      simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "a")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "a"^2*S - 2*env "a"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "a"^3*env "f"*P*S^2 - env "a"^2*env "b"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "a"^2*env "b"*env "f"*P*S - env "a"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) -
          2*env "a"*env "b"^2*env "f"*P) * hP

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.conditions rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body
    rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate])
  have hn2_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm1, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn0 hn2_0 hn2_1 ⊢
    tauto
  · simp only [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1)) *
        (env "b" + (env "a" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm1, RealFunctions.csc, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.result) =
            fun w => ((((-1) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) + (env "m" * ((env "m" + 1))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) := by
      simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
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
      simp only [e0m]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"*env "f"*Pm*S + env "b"*env "f"*Pm*((m : ℤ) : ℝ) +
          env "b"*env "f"*Pm) * hP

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

/-- `rubi4512r30` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 2),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #30: raising `m` by 1 and lowering `n` by 2. -/
theorem rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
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
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r31` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #31: raising `m` by 1. -/
theorem rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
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
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r27` with the conditions `f ≠ 0` and `n ≠ 0`. -/
def rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0), .ne
      (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #27: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, -, -, hi1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + 1) = P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n
    * (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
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
  field_simp
  subst hz2
  grind

theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r32` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #32: lowering `n` by 2. -/
theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r28` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #28: lowering `m` by 2. -/
theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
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
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r33` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "n")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #33: rewriting as another integral. -/
theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r34` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction with
    id := rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #34: lowering `n` by 1. -/
theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬a = 0 ∧ ¬f = 0) ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (a * f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-1)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r44` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #44: lowering `m` by 2. -/
theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r47` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #47: raising `m` by 1. -/
theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #35: splitting into two integrals. -/
theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.conditions
      rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.result
      rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_d : d ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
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

theorem Section04_05_01_02.real_ne_zero_of_lt_zero (a : ℝ) (h : FieldInterpretation.real.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [FieldInterpretation.real] at h

theorem Section04_05_01_02.complex_ne_zero_of_lt_zero (a : ℂ) (h : FieldInterpretation.complex.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [FieldInterpretation.complex] at h

/-- 4.5.1.2 #26: raising `n` by 1. -/
theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * (a ^ 2 + -b ^ 2) = 0 := by
    try simp only [mul_eq_zero]
    tauto
  have q2 : m + n + 1 = 0 := by
    try simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  grind

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions ++ [.ne (.var "d") (.int 0)] }

/-- 4.5.1.2 #26 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.conditions ++ [.ne (.var "d") (.int 0)]) rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.result
      rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction] at hc h0
  clear hF h
  generalize env "a" = a, env "b" = b, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .real :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .complex :=
  rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_complex

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction) rfl [] (by simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_real

theorem rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction) rfl [] (by simp [rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction_holds_complex

end

/-- 4.5.1.2 #36: lowering `n` by 2. -/
theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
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
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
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
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -3 = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0
    ∨
      P.powDefined (f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + -3 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.5.1.2 #37: raising `n` by 1. -/
theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord3 : ∀ a, I.lt a 0 → ¬a = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
  have hn := ord3 _ hl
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
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬n = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
      P.powDefined (f * n * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * n * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((hco.mul (K.hasDerivAt_comp_div (f := fun v => d * I.fn .csc (e + f * v))
    hb1.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + 1 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_root_sq_eq_and_hasDerivAt Section04_05_01_02.real_ne_zero_of_lt_zero

theorem rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Section04_05_01_02.complex_ne_zero_of_lt_zero

/-- 4.5.1.2 #49: lowering `m` by 1. -/
theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #50: raising `m` by 1. -/
theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.conditions
      rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.body
      rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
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
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_real : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, Ho1, Ho2, Ho3, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H3)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn1)
  refine ⟨⟨⟨⟨H8, hp4.1⟩, H8, hp1.1⟩, H8⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, H8,
      hp1.1⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * b * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n))) / (a * I.fn .csc (e + f * x) * (2 * m + 1) * (a + b * I.fn .csc
      (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (a * n - a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n - b * I.fn .csc (e + f * x)))) / (a * b * I.fn .csc (e + f * x) *
      (2 * m + 1) * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := rubi04_05_01_02Rule029PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, Ho1, H1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10)
      (by linear_combination d * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r := I.fn .csc
      (e + f * x) ^ k1 * d ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow])
  have hz1 : I.fn .csc (e + f * x) ^ (k1 - 2) = I.fn .csc (e + f * x) ^ k1 * (I.fn .csc
      (e + f * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 2) (r := I.fn .csc
      (e + f * x) ^ k1 * (I.fn .csc (e + f * x) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹)) (k1 - 2)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow, hz1, hz2])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz3 : I.fn .csc (e + f * x) ^ (k1 - 3) = I.fn .csc (e + f * x) ^ k1 * (I.fn .csc
      (e + f * x) ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-3) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (k1 - 3) = d ^ k1 * (d ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-3) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 2 + -1) (r :=
      I.fn .csc (e + f * x) ^ k1 * (I.fn .csc (e + f * x) ^ 3)⁻¹ * (d ^ k1 * (d ^ 3)⁻¹)) (k1 - 3)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H9, H8⟩, H9, hp2.1⟩, H9⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H8⟩, H9,
      hp2.1⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc
      (e + f * x) ^ k1 * d ^ k1 * (a * (k1 : 𝕜) - a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) / (I.fn .csc (e + f * x) ^ 2 * (m +
      (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc
      (e + f * x) ^ k1 * d ^ k1 * m) / (b * I.fn .csc (e + f * x) * (m + (k1 : 𝕜) - 1) *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + (k1 : 𝕜) - 1 = m + (k1 : 𝕜) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.fn .cot (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := rubi04_05_01_02Rule038PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H2 hn3 (L.fn.csc_ne _ H5)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨H6, H6⟩, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  have hs1 := L.root_sq _ H7
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.body (rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion,rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion,rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, rubi04_05_01_02Rule043CscTimesSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g0 g1 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g0 g1 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule027PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule028PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule030PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule031PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule034CscPowerOverLinearInCscReduction, rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule034CscPowerOverLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule044CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule046CscOverLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_02Rule046CscOverLinearInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule046CscOverLinearInCscRewriting, rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate]) (by simp)
    rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule048CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy_holds_complex : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy, rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy_holds_real : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy, rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy, rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents

