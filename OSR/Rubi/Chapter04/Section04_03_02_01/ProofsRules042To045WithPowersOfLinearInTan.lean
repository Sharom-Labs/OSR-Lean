module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas.IntegerProducts
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031 -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[1]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[2]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g2
  have nz : env "a"*env "c"+-(env "b"*env "d") ≠ 0 := by
    intro h
    apply g2
    have hb : env "b" ≠ 0 := by
      intro q
      rw [q] at g1
      have ha : env "a"=0 := by simpa using g1
      simp [ha,q] at g0
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb)
    linear_combination (env "c")^2*g1 - (env "a"*env "c"+env "b"*env "d")*h
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm]
    exact nz
  · have s1 := slopes _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals[0]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    have s2 := slopes _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals[1]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "a")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).add ((s2.const_mul ((env "d")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at h
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #43: splitting into two integrals. -/
theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.body
      rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.result rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hg1 : ¬a * c + -(b * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : a * c + -(b * d) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.2.1 #42 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.exists_intValue_neg_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer, Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.x rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.conditions rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.body rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.result
      rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.integrals rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "b") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "b" ^ 2), 1, hr0,
      (mul_ne_zero h0a (pow_ne_zero 2 h0b)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb
      hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (P.pow (env "b") ((2 : ℤ) : 𝕜) + (env "a" * (env "b" * I.tan u))) = N.monomial (-1) 1 (-2)
      0 := N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat, K.pow_two]
          linear_combination env "b" * I.tan u * he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.of_equalValues (.pow (.of_value ⟨trivial, ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by
      decide)) h0b) _ (.update (x := "x") (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" +
      ((env "d" * P.pow (env "b") ((-1 : ℤ) : 𝕜)) * (env "b" * I.tan u))) = (env "c" + (env "d" *
      I.tan u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.tan w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K ⟨⟨(definedWithPowers_square trivial), ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (H2)
  have hn3 : a * (c ^ 2 + d ^ 2) * (n + 1) ≠ 0 := by
    rw [show a * (c ^ 2 + d ^ 2) * (n + 1) = (n + 1) * a * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hv1)) (H2)
  refine ⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)))) / (a * (n + 1) *
      (a + b * I.tan (e + f * x)) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
