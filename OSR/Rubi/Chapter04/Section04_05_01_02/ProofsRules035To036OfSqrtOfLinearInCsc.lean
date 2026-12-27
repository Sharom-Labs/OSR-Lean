module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.Secant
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

def rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction with id := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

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

theorem rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule035CscToThreeHalvesOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_root_sq_eq_and_hasDerivAt Toolkit.complex_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction, rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
