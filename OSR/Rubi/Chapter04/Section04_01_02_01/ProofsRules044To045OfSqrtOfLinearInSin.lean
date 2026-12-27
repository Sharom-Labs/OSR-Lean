module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.TrigReduction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction with id := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_01_02_01.hasDerivAt_real_inv {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_01_02_01.sine_power_lowering_identity (a b c d f N S C Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 1)≠0) (hsq:Q^2=(a+b*S)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) :
    (((((((-2:ℝ)*d)*(-S*f))*(W*(c+d*S)^1))+((((-2:ℝ)*d)*C)*((N+(-1))*(W*(c+d*S)^0)*(d*(C*f)))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹))+(((((-2:ℝ)*d)*C)*(W*(c+d*S)^1))*(-((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))*((1/(2*Q))*(b*(C*f))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹)^2))) - ((1:ℝ)*((b*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))⁻¹))*((W*(c+d*S)^0)*(Q⁻¹)*((a*c*d)+((-1:ℝ)*b*(((2:ℝ)*(d^2)*(N+((-1:ℝ)*(1:ℝ))))+((c^2)*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))))+(d*((a*d)+((-1:ℝ)*b*c*(((4:ℝ)*N)+((-1:ℝ)*(3:ℝ)))))*S)))=((W*(c+d*S)^2)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have i3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g2
  have g3 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[3]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g3
  have bound : 1 < n := by rw [en] at g3;exact_mod_cast g3
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.body) :
      0<((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) ∧ (n<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hw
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
  have hN : (2*(env "n") - 1)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := (phase.sin.const_mul (env "d")).const_add (env "c")
    have binD := (phase.sin.const_mul (env "b")).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(-2)) (fun h => by dsimp; grind)
    rw [show (n+(-2))+1=n+(-1) by omega] at powD
    have denNZ : ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ)))*(Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cosD.const_mul ((-2:ℝ)*(env "d"))).mul powD).mul (Section04_01_02_01.hasDerivAt_real_inv (rootD.const_mul ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))⁻¹))).neg)
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st3 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-2)) (fun h => by grind)
      rw [show (n+(-2))+1=(n+(-1)) by omega] at st3
      have st4 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      simp only [st4,st3]
      rw [←en]
      generalize hW : (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^(n+(-2)) = W
      have A := Section04_01_02_01.sine_power_lowering_identity (env "a") (env "b") (env "c") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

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

/-- 4.1.2.1 #45: lowering `n` by 2. -/
theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.1 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬2 * n + -1 = 0 := hl.2.2
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -1 = 0) ∧ ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (2 * n + -1) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (2 * n + -1) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : 2 * n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.conditions rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.body rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.result rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H2, H4, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H8 H9
  have hn2 : c - d ≠ 0 := fun h => H2 (by linear_combination (c + d) * h)
  have hn3 : c + d ≠ 0 := fun h => H2 (by linear_combination (c - d) * h)
  have hn4 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined c d e f x H4 hn4
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn8 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (H9) ((L.root_ne_zero H7 hn6))
  refine ⟨⟨⟨H8, H7, (L.root_ne_zero H7 hn6)⟩, ⟨H8, H7⟩, hn8⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
