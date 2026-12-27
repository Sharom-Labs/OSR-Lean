module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules007To010
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.HalfAnglesImaginary
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: `1/(a + b θ)` and `1/(a + b θ)²` for `θ = arcsinh (c + d x²)` with `c² = -1`

The results contain `CoshIntegral ((a + b θ)/(2 b))`, so the statement leaves out the points where this argument is on the
branch cut. The integrals are those of `OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- The argument of `CoshIntegral` in the results. -/
abbrev Section07_01_06.linearInArcsinhOverTwoB : Expr :=
  (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

theorem Section07_01_06.ne_zero_of_arcsinh_defined_of_sq_eq_neg_one (C : HalfPowerDerivativeLaws I P) {c d t : 𝕜} (hc : c ^ 2 = -1)
    (h : I.fnDefined .arcsinh (c + d * t ^ 2)) : t ≠ 0 ∧ d ≠ 0 := by
  have h1 := (C.inv.arcsinh_root _ h).2
  constructor
  · rintro rfl
    exact h1 (by linear_combination hc)
  · rintro rfl
    exact h1 (by linear_combination hc)

/-- The root in the result of rule 10. -/
theorem Section07_01_06.sqrt_one_add_sq_eq_cosh_sinh_half_arcsinh (C : HalfPowerDerivativeLaws I P) {c y r : 𝕜} (hc : c ^ 2 = -1) (h : I.fnDefined .arcsinh y) (h1 : r = 1 + y ^ 2) :
    I.rootDefined r 2 ∧ I.root r 2 = (I.fn .cosh (I.fn .arcsinh y * 2⁻¹) + c * I.fn .sinh (I.fn .arcsinh y * 2⁻¹)) *
      (I.fn .cosh (I.fn .arcsinh y * 2⁻¹) + -(c * I.fn .sinh (I.fn .arcsinh y * 2⁻¹))) := by
  subst h1
  refine ⟨(C.inv.arcsinh_root _ h).1, ?_⟩
  rw [← C.val.cosh_arcsinh _ h]
  linear_combination (C.cosh_sinh_cos_sin_eq_half_angle (I.fn .arcsinh y)).1.1 - C.fn.hsq (I.fn .arcsinh y * 2⁻¹) +
    I.fn .sinh (I.fn .arcsinh y * 2⁻¹) ^ 2 * hc

theorem Section07_01_06.mul_inv_eq_neg_mul_inv_of_sq_eq_neg_one {c d : 𝕜} (hc : c ^ 2 = -1) (hd : d ≠ 0) : (c * d)⁻¹ = -(c * d⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp
  linear_combination -hc

/-- The cut of the argument is thin. -/
theorem Section07_01_06.branchCutsAreThin_linearInArcsinhOverTwoB {E : HeadInterpretation ℂ} {F : Expr} {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs → env "c" ^ 2 = -1 ∧ env "b" ≠ 0)
    (hF : ∀ env, TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env F →
      (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arcsinh (env "c" + env "d" * env "x" ^ 2)) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F [linearInArcsinhOverTwoB] :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t ht => by
    have C := HalfPowerDerivativeLaws.complex E
    obtain ⟨hc2, b0⟩ := hcs env hc
    refine ⟨fun v => env "b" * ((FieldInterpretation.complex.withHeadInterpretation E).root (1 + (env "c" + env "d" * v ^ 2) ^ 2) 2)⁻¹ * (2 * env "d" * v) *
      (2 * env "b")⁻¹, ht.mono fun v hv => ?_⟩
    have h := hF _ hv.1
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne] at h
    obtain ⟨v0, d0⟩ := ne_zero_of_arcsinh_defined_of_sq_eq_neg_one C hc2 h
    have hr := C.inv.arcsinh_root _ h
    have r0 := C.inv.root_ne_zero hr.1 hr.2
    have b2 : (2 : ℂ) * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
    have hd := ((((C.inv.arcsinh _ h).comp v (hasDerivAt_const_add_const_mul_sq (env "c") (env "d") v)).const_mul (env "b")).const_add
      (env "a")).mul_const (2 * env "b")⁻¹
    refine ⟨?_, ?_, ?_⟩
    · read_rule
      tauto
    · read_rule
      exact hd.congr_deriv (by ring)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero b0 (inv_ne_zero r0)) (mul_ne_zero (mul_ne_zero two_ne_zero d0) v0))
        (inv_ne_zero b2)

theorem rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.body)
    (hD : ∀ᶠ v in 𝓝 t, evalWithPowers I P (Function.update env "x" v) Section07_01_06.linearInArcsinhOverTwoB ∈ DC) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.body) t := by
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF hD ⊢
  simp only [mul_comm (2⁻¹ : 𝕜) (I.fn .arcsinh _)]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  obtain ⟨ht, hd⟩ := Section07_01_06.ne_zero_of_arcsinh_defined_of_sq_eq_neg_one C hc ha.self_of_nhds
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsinh (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [H.eventually_variable_ne_zero, H.eventually_p_ne_zero, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv (b := b) (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    ((((e1.const_mul c).fun_add e2).const_mul (-(c * d⁻¹ * (b⁻¹ * 2⁻¹)))).congr_deriv (by
      linear_combination (-(d⁻¹ * (b⁻¹ * 2⁻¹)) * (b * (2 * d * t * ((I.fn .cosh (θ t * 2⁻¹) + c * I.fn .sinh (θ t * 2⁻¹)) *
        (I.fn .cosh (θ t * 2⁻¹) + -(c * I.fn .sinh (θ t * 2⁻¹))))⁻¹)) * (a + b * θ t)⁻¹ * I.fn .cosh (θ t * 2⁻¹)) * hc))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.eventually_div_p_eq_mul_p_div] with v h6
  rw [Section07_01_06.mul_inv_eq_neg_mul_inv_of_sq_eq_neg_one hc hd] at h6
  linear_combination (b⁻¹ * 2⁻¹ * (c * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹))) +
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹))))) * h6

theorem rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (shi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (env : String → 𝕜) (hcs : ∀ c ∈ rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.body)
    (hD : ∀ᶠ v in 𝓝 t, evalWithPowers I P (Function.update env "x" v) Section07_01_06.linearInArcsinhOverTwoB ∈ DC) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.body) t := by
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, shi.head, shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def,
    C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two, pow_four_eq K] at hcs hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  obtain ⟨ht, hd⟩ := Section07_01_06.ne_zero_of_arcsinh_defined_of_sq_eq_neg_one C hc ha.self_of_nhds
  have H := C.halfAnglePairLaws_arcsinh_of_sq_eq_neg_one ht hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    Section07_01_06.sqrt_one_add_sq_eq_cosh_sinh_half_arcsinh (r := 2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) C hc h (by linear_combination -hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsinh (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [H.eventually_variable_ne_zero, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_coshIntegral_sinhIntegral_combinations shi chi hDS hb0 (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl hu.self_of_nhds hD.self_of_nhds
  have h := H.hasDerivAt_antiderivative_inv_sq (g := -(c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹))) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹))) hu.self_of_nhds
    (((e1.fun_add (e2.const_mul c)).const_mul (-(c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)))).congr_deriv (by ring))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hq, H.eventually_div_p_eq_mul_p_div] with v h5 h6
  rw [Section07_01_06.mul_inv_eq_neg_mul_inv_of_sq_eq_neg_one hc hd] at h6
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 +
    ((b ^ 2)⁻¹ * 4⁻¹ * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹))) +
    c * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹))))) * h6

theorem rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.heads rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => by
    refine ⟨(Section07_01_06.branchCutsAreThin_linearInArcsinhOverTwoB (F := rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.body) (cs := rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.conditions) (fun env hc => ?_) fun env h => ?_), fun env hc t hF => ?_⟩
    · simp only [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm] at hc
      read_rule at hc
      exact hc
    · simp only [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm] at h
      read_rule at h
      exact h.1
    · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.body [Section07_01_06.linearInArcsinhOverTwoB]).1 hv
      have h := rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
        (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.heads])))
        (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.heads])))
        (fun _ => trivial) env hc t (hF'.mono fun v hv => hv.1) (hF'.mono fun v hv => (hv.2 _ List.mem_cons_self).2)
      exact ⟨h.1, h.2.congr_deriv (evalWithPowers_undefinedOnBranchCutsOf rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.body [Section07_01_06.linearInArcsinhOverTwoB]).symm⟩⟩

theorem rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => by
    refine ⟨(Section07_01_06.branchCutsAreThin_linearInArcsinhOverTwoB (F := rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.body) (cs := rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.conditions) (fun env hc => ?_) fun env h => ?_), fun env hc t hF => ?_⟩
    · simp only [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm] at hc
      read_rule at hc
      exact hc
    · simp only [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm] at h
      read_rule at h
      exact h.1
    · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.body [Section07_01_06.linearInArcsinhOverTwoB]).1 hv
      have h := rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
        (Section08_05.sinhIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads])))
        (Section08_05.coshIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads])))
        (fun _ => trivial) env hc t (hF'.mono fun v hv => hv.1) (hF'.mono fun v hv => (hv.2 _ List.mem_cons_self).2)
      exact ⟨h.1, h.2.congr_deriv (evalWithPowers_undefinedOnBranchCutsOf rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.body [Section07_01_06.linearInArcsinhOverTwoB]).symm⟩⟩

end OSR.Rubi
