module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.MonomialPower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.Secant
import OSR.Toolkit.TrigReduction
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

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_linear_exponents_ne_zero_of_order Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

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

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
