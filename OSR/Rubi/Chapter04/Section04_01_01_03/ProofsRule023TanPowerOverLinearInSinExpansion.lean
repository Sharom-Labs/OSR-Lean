module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Sine
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- Real parameters that exclude the extra sine pole on the original domain. -/
def rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion with
  id := rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++
    [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0)),
     .or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))] }

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]
  · filter_upwards with z
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]
  · norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have i1 : intValue? (env "p" + -1) = some (p+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have i2 : intValue? (env "p" + -2) = some (p+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have delta := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[0]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at delta
  have gt := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[2]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at gt
  have g0 := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[3]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[4]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1

  have bound : 1<p := by rw [ep] at gt;exact_mod_cast gt
  have pc (z:ℝ) (src:Defined FieldInterpretation.real (Function.update env "x" z) rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.body) :
      Real.sin (env "e"+env "f"*z)≠0 := by
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at src
    rcases g0 with za | zf
    · intro h
      simp [za,h] at src
    · rcases g1 with za | hs
      · intro h
        simp [za,h] at src
      · simpa [zf] using hs
  have domain := source.self_of_nhds
  have hs := pc t domain
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at domain
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> filter_upwards [source] with z hz <;> have si := pc z hz <;>
      norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp,i1,i2,si] at hz ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,delta]
  · have d1 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[0]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
    have d2 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[1]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
    have d3 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[2]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])

    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp,i1,i2,-mul_inv_rev] at d1 d2 d3 ⊢
    let V := env "a"^2 + -(env "b"^2)
    let S := Real.sin (env "e"+env "f"*t)
    let C := Real.cos (env "e"+env "f"*t)
    let Y := env "g"*Real.tan (env "e"+env "f"*t)
    have h1 : Y ^ (p+(-1))=Y^(p+(-2))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p+(-1)=(p+(-2))+1 by omega)).trans (Toolkit.zpow_succ_eq_mul Y _ (by omega))
    have h2 : Y^p=Y^(p+(-1))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p=(p+(-1))+1 by omega)).trans (Toolkit.zpow_succ_eq_mul Y _ (by omega))
    have D := ((d1.const_mul (env "a"*V⁻¹)).sub (d2.const_mul (env "b"*env "g"*V⁻¹))).sub (d3.const_mul (env "a"^2*env "g"^2*V⁻¹))
    convert D using 1
    · dsimp [Y] at h1 h2
      rw [h2,h1]
      dsimp [V]
      rw [Real.tan_eq_sin_div_cos]
      have h := Toolkit.tan_sq_div_linear_sine_decomposition (env "a") (env "b") (env "g") S C ((env "g"*(S/C))^(p+(-2))) (by simpa [sub_eq_add_neg] using delta)
        hs (by dsimp [C];tauto) (by dsimp [S];tauto) (Real.sin_sq_add_cos_sq _)
      simpa only [S,C,sub_eq_add_neg] using h.symm

/-- Real native powers on the positive chart, including the fractional cases
1<p<2 that are excluded by the current interpreter. -/
theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_result_hasDerivAt_integrand_real (a b g p z t:ℝ) (P Q R:ℝ → ℝ)
    (delta:a^2-b^2≠0) (hs:Real.sin z≠0) (hc:Real.cos z≠0)
    (hv:a+b*Real.sin z≠0) (base:0<g*Real.tan z)
    (one:HasDerivAt P ((g*Real.tan z)^p*(Real.sin z^2)⁻¹) t)
    (two:HasDerivAt Q ((g*Real.tan z)^(p-1)*(Real.cos z)⁻¹) t)
    (three:HasDerivAt R ((g*Real.tan z)^(p-2)*(a+b*Real.sin z)⁻¹) t) :
    HasDerivAt (fun x=>a*(a^2-b^2)⁻¹*P x-b*g*(a^2-b^2)⁻¹*Q x-a^2*g^2*(a^2-b^2)⁻¹*R x)
      ((g*Real.tan z)^p*(a+b*Real.sin z)⁻¹) t := by
  let X := g*Real.tan z
  have p1 : X^(p-1)=X^(p-2)*X := by
    conv_lhs => rw [show p-1=(p-2)+1 by ring,Real.rpow_add base,Real.rpow_one]
  have p2 : X^p=X^(p-1)*X := by
    conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add base,Real.rpow_one]
  apply (((one.const_mul _).sub (two.const_mul _)).sub (three.const_mul _)).congr_deriv
  dsimp [X] at p1 p2
  rw [p2,p1,Real.tan_eq_sin_div_cos]
  exact Toolkit.tan_sq_div_linear_sine_decomposition a b g (Real.sin z) (Real.cos z) _ delta hs hc hv (Real.sin_sq_add_cos_sq _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #23: splitting into three integrals. -/
theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cs : List Condition) (hcs : ∀ env, (∀ k ∈ cs, ConditionHoldsWithPowers I P env k) →
      ¬env "a" ^ 2 + -env "b" ^ 2 = 0 ∧ I.lt 1 (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.body rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.result rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals := by
  intro env hk t hF
  replace hcs := hcs env hk
  clear hk
  simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hr : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.sin (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.real
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.complex
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_real : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.real
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_complex : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.complex
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

end

end OSR.Rubi
