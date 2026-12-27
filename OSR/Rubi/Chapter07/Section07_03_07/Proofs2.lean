module

public import OSR.Rubi.Chapter05.Section05_03_07.RuleLemmas
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules043To050OfArctanhOrArccothOfTanOrCot
public import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.HyperbolicSine
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.Section07_03_07

section
open OSR OSR.Calculus Filter Topology

/-- After writing tanh or coth as an exponential Toolkit.quotient, the exceptional
guard (c-d)²=1 cancels one factor in the derivative of artanh. -/
theorem hasDerivAt_artanh_linear_in_exponential_quotient {s z c d : ℝ} (hs : s^2=1)
    (guard : (c-d)^2=1) (nonzero : Toolkit.expOfTwoTimes z+s ≠ 0)
    (lo : -1 < c+d*Toolkit.exponentialQuotientValue s z) (hi : c+d*Toolkit.exponentialQuotientValue s z < 1) :
    c-d + s*c*Toolkit.expOfTwoTimes z ≠ 0 ∧ HasDerivAt (fun v => Real.artanh (c+d*Toolkit.exponentialQuotientValue s v))
      (-(c-d + s*c*Toolkit.expOfTwoTimes z)⁻¹) z := by
  have pe : 0 < Toolkit.expOfTwoTimes z := Real.exp_pos _
  have ok : 1 - (c+d*Toolkit.exponentialQuotientValue s z)^2 ≠ 0 := by nlinarith
  have core : (1-(c+d*Toolkit.exponentialQuotientValue s z)^2)*(Toolkit.expOfTwoTimes z+s)^2 =
      -4*d*s*Toolkit.expOfTwoTimes z*(c-d+s*c*Toolkit.expOfTwoTimes z) := by
    rw [Toolkit.exponentialQuotientValue]
    field_simp [nonzero]
    grobner
  have denom : c-d+s*c*Toolkit.expOfTwoTimes z ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at core
    exact (mul_ne_zero ok (pow_ne_zero _ nonzero)) core
  have ed : HasDerivAt Toolkit.expOfTwoTimes (2 * Toolkit.expOfTwoTimes z) z := by
    refine ((Real.hasDerivAt_exp (2*z)).comp z ((hasDerivAt_id z).const_mul 2)).congr_deriv ?_
    dsimp [Toolkit.expOfTwoTimes]; ring
  have dq := (ed.sub_const s).div (ed.add_const s) nonzero
  have du := (dq.const_mul d).const_add c
  change HasDerivAt (fun v => c + d*Toolkit.exponentialQuotientValue s v) _ z at du
  have outer := Toolkit.hasDerivAt_artanh_of_mem (x := c+d*Toolkit.exponentialQuotientValue s z) lo hi
  have hd := outer.comp z du
  refine ⟨denom, ?_⟩
  change HasDerivAt (Real.artanh ∘ fun v => c+d*Toolkit.exponentialQuotientValue s v) _ z
  apply hd.congr_deriv
  exact Toolkit.exponential_quotient_derivative_eq_neg_inv nonzero ok denom core

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one_ne_zero _root_.OSR.Toolkit.real_sinh_one_ne_zero _root_.OSR.Toolkit.sin_arctan_half_ne_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.coth_one_ne_zero _root_.OSR.Toolkit.cot_arctan_half_eq_two _root_.OSR.Toolkit.cos_arctan_two_ne_zero
open OSR OSR.Calculus Filter Topology

theorem cot_eq_inv_tan (z : ℝ) : Real.cot z = (Real.tan z)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]

theorem eventually_tan_arctan_add_mem (a : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 a) : ∀ᶠ w in 𝓝 (0:ℝ), Real.tan (Real.arctan a+w) ∈ s := by
  have c : ContinuousAt (fun w:ℝ => Real.tan (Real.arctan a+w)) 0 :=
    ContinuousAt.comp (g := Real.tan)
      (by simpa using Real.continuousAt_tan.2 (Real.cos_arctan_pos a).ne') (by fun_prop)
  exact c (by simpa [Real.tan_arctan] using hs)

/-- All parameters 1, except `a`. -/
noncomputable def sampleOnesExceptA (a : ℝ) (s : String) : ℝ := if s="a" then a else 1

theorem exists_linear_power_mul_arccot_tanh_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_,?_⟩
  · norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'
  · norm_num [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_linear_power_mul_arccot_tanh_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.body :=
  let ⟨env,t,h,d,_⟩ := exists_linear_power_mul_arccot_tanh_integrand_ne_zero
  ⟨env,t,h,d⟩

theorem linearPowerTimesArccotOfTanhNondegenerateRule_applies_with_nonzero_integrand : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule.body ≠ 0 :=
  let ⟨env,t,h,d,z⟩ := exists_linear_power_mul_arccot_tanh_integrand_ne_zero
  ⟨env,t,fun g hg => h g (by simp [Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction] at hg ⊢; tauto),d,z⟩

theorem linearPowerTimesArccotOfTanhNondegenerateRule_applies_somewhere : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Toolkit.linearPowerTimesArccotOfTanhNondegenerateRule.body :=
  let ⟨env,t,h,d,_⟩ := linearPowerTimesArccotOfTanhNondegenerateRule_applies_with_nonzero_integrand
  ⟨env,t,h,d⟩

theorem exists_linear_power_mul_arccot_coth_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_,?_⟩
  · norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [RealFunctions.coth, p.ne']⟩
  · norm_num [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_linear_power_mul_arccot_coth_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.body :=
  let ⟨env,t,h,d,_⟩ := exists_linear_power_mul_arccot_coth_integrand_ne_zero
  ⟨env,t,h,d⟩

theorem linearPowerTimesArccotOfCothNondegenerateRule_applies_with_nonzero_integrand : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Toolkit.linearPowerTimesArccotOfCothNondegenerateRule.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Toolkit.linearPowerTimesArccotOfCothNondegenerateRule.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Toolkit.linearPowerTimesArccotOfCothNondegenerateRule.body ≠ 0 :=
  let ⟨env,t,h,d,z⟩ := exists_linear_power_mul_arccot_coth_integrand_ne_zero
  ⟨env,t,fun g hg => h g (by simp [Toolkit.linearPowerTimesArccotOfCothNondegenerateRule,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction] at hg ⊢; tauto),d,z⟩

theorem linearPowerTimesArccotOfCothNondegenerateRule_applies_somewhere : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ Toolkit.linearPowerTimesArccotOfCothNondegenerateRule.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Toolkit.linearPowerTimesArccotOfCothNondegenerateRule.body :=
  let ⟨env,t,h,d,_⟩ := linearPowerTimesArccotOfCothNondegenerateRule_applies_with_nonzero_integrand
  ⟨env,t,h,d⟩

theorem exists_linear_power_mul_arccoth_tan_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA (Real.arctan 2),0,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [eventually_tan_arctan_add_mem 2 (lt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with w hw
    norm_num [rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tan (Real.arctan 2+w) := by linarith
    rw [cot_eq_inv_tan]
    exact ⟨⟨fun z => p.ne' (by rw [Real.tan_eq_sin_div_cos,z,div_zero]), p.ne'⟩,
      by linarith [inv_pos.2 p], inv_lt_one_of_one_lt₀ hw⟩
  · norm_num [rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_linear_power_mul_arccoth_tan_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.body :=
  let ⟨env,t,h,d,_⟩ := exists_linear_power_mul_arccoth_tan_integrand_ne_zero
  ⟨env,t,h,d⟩

theorem exists_linear_power_mul_arccoth_cot_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA (Real.arctan (1/2)),0,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [eventually_tan_arctan_add_mem (1/2) (Ioo_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num))] with w hw
    norm_num [rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    rw [cot_eq_inv_tan]
    exact ⟨⟨fun z => hw.1.ne' (by rw [Real.tan_eq_sin_div_cos,z,zero_div]), inv_ne_zero hw.1.ne'⟩,
      by linarith [hw.1], hw.2⟩
  · norm_num [rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_linear_power_mul_arccoth_cot_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.body :=
  let ⟨env,t,h,d,_⟩ := exists_linear_power_mul_arccoth_cot_integrand_ne_zero
  ⟨env,t,h,d⟩

theorem exists_arccot_tanh_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi05_03_07Rule046ArccotOfTanhReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule046ArccotOfTanhReduction.body := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_⟩
  · norm_num [rubi05_03_07Rule046ArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule046ArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'

theorem exists_arccot_coth_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi05_03_07Rule048ArccotOfCothReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule048ArccotOfCothReduction.body := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_⟩
  · norm_num [rubi05_03_07Rule048ArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule048ArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [RealFunctions.coth, p.ne']⟩

theorem exists_arccoth_tan_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi07_03_07Rule044ArccothOfTanReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule044ArccothOfTanReduction.body := by
  refine ⟨Toolkit.sampleWithBZeroAndGivenAF (Real.arctan 2) 1,0,?_,?_⟩
  · norm_num [rubi07_03_07Rule044ArccothOfTanReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule044ArccothOfTanReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF]

theorem exists_arccoth_cot_integrand_eventually_defined : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rubi07_03_07Rule046ArccothOfCotReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule046ArccothOfCotReduction.body := by
  refine ⟨Toolkit.sampleWithBZeroAndGivenAF (Real.arctan (1/2)) 1,0,?_,?_⟩
  · norm_num [rubi07_03_07Rule046ArccothOfCotReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule046ArccothOfCotReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF]

/-- The nonempty witnesses also have a nonzero integrand at the centre, including
the environments where the unguarded weighted output divides by zero. -/
theorem exists_arccot_tanh_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi05_03_07Rule046ArccotOfTanhReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule046ArccotOfTanhReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_07Rule046ArccotOfTanhReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_,?_⟩
  · norm_num [rubi05_03_07Rule046ArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule046ArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'
  · norm_num [rubi05_03_07Rule046ArccotOfTanhReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_arccot_coth_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi05_03_07Rule048ArccotOfCothReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_07Rule048ArccotOfCothReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_07Rule048ArccotOfCothReduction.body ≠ 0 := by
  refine ⟨sampleOnesExceptA 1,0,?_,?_,?_⟩
  · norm_num [rubi05_03_07Rule048ArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [rubi05_03_07Rule048ArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [RealFunctions.coth, p.ne']⟩
  · norm_num [rubi05_03_07Rule048ArccotOfCothReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleOnesExceptA,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_arccoth_tan_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule044ArccothOfTanReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule044ArccothOfTanReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule044ArccothOfTanReduction.body ≠ 0 := by
  refine ⟨Toolkit.sampleWithBZeroAndGivenAF (Real.arctan 2) 1,0,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule044ArccothOfTanReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule044ArccothOfTanReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [rubi07_03_07Rule044ArccothOfTanReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem exists_arccoth_cot_integrand_ne_zero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule046ArccothOfCotReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule046ArccothOfCotReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule046ArccothOfCotReduction.body ≠ 0 := by
  refine ⟨Toolkit.sampleWithBZeroAndGivenAF (Real.arctan (1/2)) 1,0,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule046ArccothOfCotReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule046ArccothOfCotReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [rubi07_03_07Rule046ArccothOfCotReduction,Toolkit.ruleWithConditionFNonzero,Toolkit.conditionFIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBZeroAndGivenAF,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

end

end OSR.Rubi.Section07_03_07
