module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.MiscellaneousTrigonometric
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_holds_complex_only_if_b_ne_zero (extra:List Condition)
    (valid : ReductionHolds .complex "x" (rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.conditions++extra)
      rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.body rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.result rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals) (env:String → ℂ)
    (gs : ∀ c ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.conditions++extra,c.Holds .complex env) (t:ℂ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .complex (Function.update env "x" z) rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals[0]! ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting])).self_of_nhds
  norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Defined,eval,FieldInterpretation.complex] at H
  tauto

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_holds_real_only_if_b_ne_zero (extra:List Condition)
    (valid : ReductionHolds .real "x" (rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.conditions++extra)
      rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.body rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.result rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals) (env:String → ℝ)
    (gs : ∀ c ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.body) :
    env "b" ≠ 0 := by
  have H := ((valid env gs t hs).1 _ (show rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals[0]! ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting])).self_of_nhds
  norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Defined,eval,FieldInterpretation.real] at H
  tauto

/-- All principal powers agree once the two complex bases themselves agree. -/
theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_integrand_eq_mul_exp_pow (a b u v n : ℂ) (hs:a^2+b^2=0) (hb:b≠0) :
    u*((a*Complex.cos v+b*Complex.sin v)^n)=u*((a*Complex.exp (-(a*b⁻¹)*v))^n) := by
  rw [Toolkit.cos_sin_combination_eq_exp_of_sq_add_sq a b v hs hb]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate : CalculusRule := { rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting with id := rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))] ++ [(.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.Holds .complex := by
  intro env gs t source
  have h := gs _ (show rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.conditions[0]! ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.conditions by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate])
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.conditions by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate])
  norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex] at h hb
  have eq := Toolkit.cos_sin_combination_eq_exp_of_sq_add_sq _ _ (env "v") h hb
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Defined,eval,FieldInterpretation.complex,hn] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Defined,eval,FieldInterpretation.complex,hn,hb] at hz ⊢
    simpa [eq] using hz
  · filter_upwards with z
    simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Defined]
  · have d := slopes _ (show rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.integrals[0]! ∈ rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.integrals by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate])
    norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hn] at d ⊢
    simpa [eq] using d

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleBodyDefinedNearAndNonzero FieldInterpretation.complex rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate env t := by
  let env : String → ℂ := fun s => if s="a" then Complex.I else if s="v" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,Complex.I_sq]
  · filter_upwards with z
    norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,Defined,eval,FieldInterpretation.complex]
  · norm_num [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate,rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,eval,FieldInterpretation.complex,Complex.I_ne_zero]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule099TwoCotsReduction_holds_real_integer_exponents : rubi04_07_09Rule099TwoCotsReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule099TwoCotsReduction.conditions rubi04_07_09Rule099TwoCotsReduction.body rubi04_07_09Rule099TwoCotsReduction.result rubi04_07_09Rule099TwoCotsReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hbd : env "b" ^ 2 = env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_07_09Rule099TwoCotsReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im1] at h; linear_combination h
  have hne : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_09Rule099TwoCotsReduction])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
    intro h0; apply h; linear_combination h0
  have hb0 : env "b" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "d" = 0 := by nlinarith
    rw [this]; ring
  have hd0 : env "d" ≠ 0 := by
    intro h0; apply hne; rw [h0] at hbd ⊢; have : env "b" = 0 := by nlinarith
    rw [this]; ring
  have hK1 : (env "b" * env "c" + -(env "a" * env "d")) * (env "d")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hd0)
  have hK2 : (env "b" * env "c" + -(env "a" * env "d")) * (env "b")⁻¹ ≠ 0 :=
    mul_ne_zero (by intro h; apply hne; linear_combination h) (inv_ne_zero hb0)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule099TwoCotsReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule099TwoCotsReduction, Defined, eval, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢ <;>
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule099TwoCotsReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    tauto
  · simp only [rubi04_07_09Rule099TwoCotsReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule099TwoCotsReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht hΦ ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add ((hΦ.const_mul _).neg)
        | exact (((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ.const_mul _)
        | exact ((((hasDerivAt_id t).const_mul _).mul_const _).neg).add (hΦ.const_mul _)) ?_
    have hdb : env "d" = env "b" ∨ env "d" = -env "b" := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbd with h | h
      · exact Or.inl h.symm
      · right; linear_combination h
    rcases hdb with hdb | hdb
    · try rw [hdb] at ht
      rw [hdb]
      have hδ : env "c" - env "a" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * env "b")) * (env "b")⁻¹ = env "c" - env "a" by field_simp; ring]
      rw [show env "c" + env "b" * t = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at *
      have nS : Real.sin (env "a" + env "b" * t) ≠ 0 := ht.1
      have nSv : Real.sin ((env "a" + env "b" * t) + (env "c" - env "a")) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "b" * t) + (env "c" - env "a")) = (env "a" + env "b" * t) + (env "c" - env "a") by ring] at this
      simp only [Real.sin_add (env "a" + env "b" * t) (env "c" - env "a"), Real.cos_add (env "a" + env "b" * t) (env "c" - env "a")] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "c" - env "a")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "c" - env "a") = SD at *
      generalize Real.cos (env "c" - env "a") = CD at *
      have hD0 : CD * S + C * SD ≠ 0 := by
        intro h; first | exact nCv (by linear_combination h) | exact nSv (by linear_combination h) | exact nCv (by linear_combination -h) | exact nSv (by linear_combination -h)
      field_simp
      linear_combination (-CD) * hr + (0) * hrD
    · try rw [hdb] at ht
      rw [hdb]
      have hσ : env "a" + env "c" ≠ 0 := by intro h; apply hne; rw [hdb]; linear_combination env "b" * h
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (-env "b")⁻¹ = -(env "a" + env "c") by field_simp; ring]
      try rw [show (env "b" * env "c" + -(env "a" * -env "b")) * (env "b")⁻¹ = env "a" + env "c" by field_simp; ring]
      rw [show env "c" + -env "b" * t = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at *
      have nS : Real.sin (env "a" + env "b" * t) ≠ 0 := ht.1
      have nSv : Real.sin ((env "a" + env "c") - (env "a" + env "b" * t)) ≠ 0 := by have := ht.2; rwa [show ((env "a" + env "c") - (env "a" + env "b" * t)) = (env "a" + env "c") - (env "a" + env "b" * t) by ring] at this
      simp only [Real.sin_sub (env "a" + env "c") (env "a" + env "b" * t), Real.cos_sub (env "a" + env "c") (env "a" + env "b" * t), Real.sin_neg, Real.cos_neg] at *
      have hr := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      have hrD := Real.sin_sq_add_cos_sq (env "a" + env "c")
      generalize Real.sin (env "a" + env "b" * t) = S at *
      generalize Real.cos (env "a" + env "b" * t) = C at *
      generalize Real.sin (env "a" + env "c") = SD at *
      generalize Real.cos (env "a" + env "c") = CD at *
      field_simp
      linear_combination (-CD) * hr + (0) * hrD

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_07_09.isotropic_cos_add_sin_eq_exp_complex (a b v : ℂ) (h : a ^ 2 + b ^ 2 = 0) (hb : b ≠ 0) :
    a * FieldInterpretation.complex.cos v + b * FieldInterpretation.complex.sin v = a * FieldInterpretation.complex.exp (-(a * b⁻¹ * v)) := by
  change a * Complex.cos v + b * Complex.sin v = a * Complex.exp (-(a * b⁻¹ * v))
  have h2 : (a - Complex.I * b) * (a + Complex.I * b) = 0 := by
    linear_combination h - b ^ 2 * Complex.I_sq
  rcases mul_eq_zero.1 h2 with h | h
  · have ha : a = Complex.I * b := by linear_combination h
    rw [ha, show -(Complex.I * b * b⁻¹ * v) = -v * Complex.I by field_simp, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    linear_combination b * Complex.sin v * Complex.I_sq
  · have ha : a = -(Complex.I * b) := by linear_combination h
    rw [ha, show -(-(Complex.I * b) * b⁻¹ * v) = v * Complex.I by field_simp, Complex.exp_mul_I]
    linear_combination b * Complex.sin v * Complex.I_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.9 #100: Euler's formula, where `a ^ 2 + b ^ 2 = 0`. -/
theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hE : ∀ a b v : 𝕜, a ^ 2 + b ^ 2 = 0 → b ≠ 0 → a * I.cos v + b * I.sin v = a * I.exp
      (-(a * b⁻¹ * v))) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.conditions
      rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.body rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.result
      rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate, rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v" = v_ at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb⟩ := hcs
  rw [hE a b v_ h0 hb] at *
  exact ⟨⟨Or.inl hb, hF⟩, fun Φ h1 => h1⟩

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_off_all_cuts : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_07_09.isotropic_cos_add_sin_eq_exp_complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_holds_complex_integer_exponents : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate) rfl []
    (by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting, rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate]) (by simp)
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_holds_off_all_cuts : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate) rfl []
    (by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting, rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate]) (by simp)
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_off_all_cuts
