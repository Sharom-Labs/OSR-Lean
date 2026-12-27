module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RuleApplicability
public import OSR.Toolkit.Tangent
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate : CalculusRule := { rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion with id := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.id ++ "Nondegenerate",conditions := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions ++ [Toolkit.conditionBCPlusADNonzero] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_holds_complex_integer_exponents : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions[0]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions[1]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions[2]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions[3]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g3
  have nz := g3
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm]
    exact nz
  · have s1 := slopes _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.integrals[0]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.integrals by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    have s2 := slopes _ (show rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.integrals[1]! ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.integrals by simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "A"*env "b"+env "a"*env "B")*(env "b"*env "c"+env "a"*env "d")⁻¹)).add ((s2.const_mul ((env "B"*env "c"+-(env "A"*env "d"))*(env "b"*env "c"+env "a"*env "d")⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at h
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_only_if_b_mul_c_add_a_mul_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .complex "x" (rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions ++ extra) rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals)
    (env : String → ℂ) (gs : ∀ c ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions ++ extra,c.Holds .complex env) (t : ℂ)
    (hs : ∀ᶠ z in 𝓝 t, Defined .complex (Function.update env "x" z) rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body) :
    env "b"*env "c"+env "a"*env "d"≠0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_two_integral_reduction .complex _ _ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[0]!.2 rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals[1]!.2 _ valid env gs t hs
  norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues] at H
  tauto

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_not_holds_complex_integer_exponents : ¬ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.Holds .complex := by
  intro valid
  let env : String → ℂ := fun v => if v="a" then Complex.I else if v="b" then 1 else if v="c" then -Complex.I else if v="d" then 1 else if v="A" then 1 else 0
  have gs : ∀ c ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions ++ [],c.Holds .complex env := by
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,Complex.I_sq,← two_mul,Complex.I_ne_zero]
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), Defined .complex (Function.update env "x" z) rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body := by
    filter_upwards with z
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,env,Defined,eval,FieldInterpretation.complex,Complex.I_ne_zero]
  have H := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_only_if_b_mul_c_add_a_mul_d_ne_zero [] valid env gs 0 hs
  simp [env] at H

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_03_01Rule005PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion
  _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.3.1 #13: splitting into two integrals. -/
theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.conditions
      rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.body
      rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.result rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz5 : c + d * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : A * b + a * B = w2 at *
  generalize hw3 : b * c + a * d = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_holds_complex : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.3.1 #13 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = -i`, the result divides by `b c + a d
  = 0`. -/
theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_not_holds_complex :
    ¬rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "A" then 1 else if s = "B" then 0 else if s = "d"
    then -Complex.I else 0
  have hcs : ∀ c ∈ rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body := by
    simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals.lookup s).getD
        rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body) * v)
    (fun i hi => by
      have hJ : ((rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals.lookup i.1).getD rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body)
        = i.2 := by
        simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion] at hi
        rcases hi with rfl | rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0B : env "B" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have he1 : env "A" * env "b" + env "a" * env "B" = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 2) rfl)).2.2
    have he3 : env "a" * env "A" = env "b" * env "B" := mul_left_cancel₀ h0a <| by
      linear_combination env "A" * he - env "b" * he1
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "b") (by decide) (by decide)) (.var (m :=
      "B") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "b" * env "B"), 1, hr0, (mul_ne_zero
      h0b h0B), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "A" + (env "B" * I.tan u)) = N.monomial (-1) 1 (-2) 0 := N.mon_of_mul ha (by
          rw [hb]
          simp only [zpow_ofNat]
          linear_combination he3 + I.tan u * he1)
      hq
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "A") (.app2 .mul (.var "B")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "A" + (env "B" * I.tan w))) hφ).trans g1
    have g3 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg3 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g3
    exact MonomialQuotientValue.congr (.mul_monomial_right vg1 (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) vg3 ⟨trivial, ⟨trivial,
      trivial⟩⟩ (show (env "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from
      (by
          push_cast
          ring)))
      (.of_equalValues (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm)))) (S.var (by decide)) (by decide))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d")
      (.int 2))) (.int 0)]}

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H4)) (H8)
  have hn3 : a * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show a * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * a * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H8)
  refine ⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, H13⟩, ⟨⟨⟨⟨⟨H13, H10⟩, H13, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)) * (-(A * d) + B * c)) /
      (a * (n + 1) * (a + b * I.tan (e + f * x)) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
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

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
