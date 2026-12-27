module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.MiscellaneousTrigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAngle
import OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To005OfProductsOfSinAndCosPowers
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi : ¬ 0 < Real.cos Toolkit.fiveQuartersPi + Real.sin Toolkit.fiveQuartersPi + 1 := by
  rw [Toolkit.fiveQuartersPi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

theorem Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi : ∀ᶠ w in 𝓝 Toolkit.fiveQuartersPi, 0 < Real.sin (2*w) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < Real.sin (2 * Toolkit.fiveQuartersPi) by rw [Toolkit.sin_two_mul_fiveQuartersPi]; norm_num))

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_07_04Rule024CosOverSqrtSinClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment Toolkit.fiveQuartersPi
  · intro c hc
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards [Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi] with w hw
    norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, Toolkit.sin_two_mul_fiveQuartersPi, Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi]

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_07_04Rule025SinOverSqrtSinClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment Toolkit.fiveQuartersPi
  · intro c hc
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards [Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi] with w hw
    norm_num [rubi04_07_04Rule025SinOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rubi04_07_04Rule025SinOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, Toolkit.sin_two_mul_fiveQuartersPi, Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #23: raising `p` by 1. -/
theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule023SinTimesSinPowerReduction.conditions
      rubi04_07_04Rule023SinTimesSinPowerReduction.body rubi04_07_04Rule023SinTimesSinPowerReduction.result
      rubi04_07_04Rule023SinTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule023SinTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_real : rubi04_07_04Rule023SinTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_complex : rubi04_07_04Rule023SinTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The point `x = arccos(3/5) + π`, where `cos x = -3/5` and `sin x = -4/5`. -/
def Section04_07_04.thirdQuadrant : ℝ := Real.arccos (3 / 5) + Real.pi

theorem Section04_07_04.thirdQuadrant_cos : Complex.cos (thirdQuadrant : ℂ) = -(3 / 5) := by
  rw [← Complex.ofReal_cos, thirdQuadrant, Real.cos_add_pi, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

theorem Section04_07_04.thirdQuadrant_sin : Complex.sin (thirdQuadrant : ℂ) = -(4 / 5) := by
  rw [← Complex.ofReal_sin, thirdQuadrant, Real.sin_add_pi, Real.sin_arccos,
    show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem Section04_07_04.thirdQuadrant_sin_two_mul : Complex.sin (2 * (thirdQuadrant : ℂ)) = ((24 / 25 : ℝ) : ℂ) := by
  rw [Complex.sin_two_mul, thirdQuadrant_cos, thirdQuadrant_sin]
  norm_num

theorem Section04_07_04.sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : ComplexFunctions.sqrt (r : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

/-- `ln(cos x + sin x + √sin 2x)` jumps at that point. -/
theorem Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (thirdQuadrant : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v + ComplexFunctions.sqrt (Complex.sin (2 * v))))
      (thirdQuadrant : ℂ) := by
  intro h
  have hS : Complex.sin (2 * (thirdQuadrant : ℂ)) ∈ Complex.slitPlane := by
    rw [thirdQuadrant_sin_two_mul, Complex.ofReal_mem_slitPlane]
    norm_num
  have h1 : HasStrictDerivAt ComplexFunctions.sqrt (2⁻¹ * (ComplexFunctions.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))))⁻¹)
      (Complex.sin (2 * (thirdQuadrant : ℂ))) := by
    have h2 := (hasStrictDerivAt_id (Complex.sin (2 * (thirdQuadrant : ℂ)))).cpow_const (c := 2⁻¹) hS
    have h3 := InverseFunctionDerivativeLaws.complex.root _ ⟨intValue?_two_complex, Or.inl hS⟩ (Complex.slitPlane_ne_zero hS)
    exact h2.congr_deriv (h2.hasDerivAt.unique h3)
  have h2 : HasStrictDerivAt (fun v : ℂ => Complex.sin (2 * v)) (Complex.cos (2 * (thirdQuadrant : ℂ)) * 2) (thirdQuadrant : ℂ) :=
    (Complex.hasStrictDerivAt_sin _).comp _ (((hasStrictDerivAt_id _).const_mul 2).congr_deriv (mul_one _))
  have h3 := ((Complex.hasStrictDerivAt_cos (thirdQuadrant : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (thirdQuadrant : ℂ))).fun_add
    (h1.comp (thirdQuadrant : ℂ) h2)
  have r0 : (0 : ℝ) < √(24 / 25) := Real.sqrt_pos.2 (by norm_num)
  have r1 : √(24 / 25 : ℝ) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have e : Complex.cos (thirdQuadrant : ℂ) + Complex.sin (thirdQuadrant : ℂ) + ComplexFunctions.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))) =
      ((√(24 / 25) - 7 / 5 : ℝ) : ℂ) := by
    rw [thirdQuadrant_sin_two_mul, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    push_cast
    ring
  refine Section01_01_01_01.not_continuousAt_log_of_neg_real_value h3 ?_ ?_ ?_ ?_
  · rw [Complex.cos_two_mul, thirdQuadrant_sin_two_mul, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    have : (√(24 / 25 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have h5 : (√(24 / 25 : ℝ) : ℂ) ≠ ((7 / 5 : ℝ) : ℂ) := by exact_mod_cast (by linarith : √(24 / 25 : ℝ) ≠ 7 / 5)
    intro h6
    field_simp at h6
    apply h5
    push_cast
    linear_combination h6 / 5
  · change (Complex.cos _ + Complex.sin _ + ComplexFunctions.sqrt (Complex.sin (2 * _))).re < 0
    rw [e, Complex.ofReal_re]
    linarith
  · change (Complex.cos _ + Complex.sin _ + ComplexFunctions.sqrt (Complex.sin (2 * _))).im = 0
    rw [e, Complex.ofReal_im]
  · refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_left, Function.comp_apply]
    field_simp

/-- `b = 1`, `d = 2`, `a = c = 0`. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (s : String) : ℂ := if s = "b" then 1 else if s = "d" then 2 else 0

theorem Section04_07_04.eventually_sin_two_mul_mem_slitPlane : ∀ᶠ v : ℂ in 𝓝 (thirdQuadrant : ℂ), Complex.sin (2 * v) ∈ Complex.slitPlane :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.sin (2 * v)) _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
    rw [thirdQuadrant_sin_two_mul, Complex.ofReal_mem_slitPlane]
    norm_num))

theorem Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant : ContinuousAt (fun v : ℂ => ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (thirdQuadrant : ℂ) := by
  have h : 1 - (Complex.cos (thirdQuadrant : ℂ) + -Complex.sin (thirdQuadrant : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    rw [thirdQuadrant_cos, thirdQuadrant_sin, show (1 : ℂ) - (-(3 / 5) + - -(4 / 5)) ^ 2 = ((24 / 25 : ℝ) : ℂ) by norm_num,
      Complex.ofReal_mem_slitPlane]
    norm_num
  exact ContinuousAt.comp (f := fun v : ℂ => Complex.cos v + -Complex.sin v) (g := ComplexFunctions.arcsin)
    (InverseFunctionDerivativeLaws.complex.arcsin _ h (Complex.slitPlane_ne_zero h)).continuousAt (by fun_prop)

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_04Rule024CosOverSqrtSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (by
    intro c hc
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (Section04_07_04.thirdQuadrant : ℂ)
    (Section04_07_04.eventually_sin_two_mul_mem_slitPlane.mono fun v hv => by
      have h0 := (EllipticRadicandLaws.complex .none).root_ne_zero ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : ComplexFunctions.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rubi04_07_04Rule024CosOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant (k := 2⁻¹) (f := fun v => -2⁻¹ * ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rubi04_07_04Rule024CosOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  ring

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_04Rule025SinOverSqrtSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (by
    intro c hc
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (Section04_07_04.thirdQuadrant : ℂ)
    (Section04_07_04.eventually_sin_two_mul_mem_slitPlane.mono fun v hv => by
      have h0 := (EllipticRadicandLaws.complex .none).root_ne_zero ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : ComplexFunctions.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rubi04_07_04Rule025SinOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant (k := -2⁻¹) (f := fun v => -2⁻¹ * ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rubi04_07_04Rule025SinOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem Section04_07_04.arcsin_defined_at_cos_sub_sin {E : HeadInterpretation ℂ} {a b t : ℂ} (h : (complexAwayFromLogCut E).rootDefined ((complexAwayFromLogCut E).sin (2 * a + 2 * b * t)) 2)
    (h0 : (complexAwayFromLogCut E).sin (2 * a + 2 * b * t) ≠ 0) :
    (complexAwayFromLogCut E).fnDefined .arcsin ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) := by
  have e : 1 - ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) ^ 2 = (complexAwayFromLogCut E).sin (2 * a + 2 * b * t) := by
    rw [(sin_and_cos_double_angle (InterpretationLaws.complex_away_from_log_cut E).fn a b t).1]
    linear_combination -(InterpretationLaws.complex_away_from_log_cut E).fn.sq (a + b * t)
  change 1 - ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) ^ 2 ∈ Complex.slitPlane
  rw [e]
  exact h.2.resolve_right h0

/-- `rubi04_07_04Rule024CosOverSqrtSinClosedForm` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_07_04Rule024CosOverSqrtSinClosedForm with
  id := rubi04_07_04Rule024CosOverSqrtSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.conditions rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.body
    rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := InterpretationLaws.complexWithHeads E
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule024CosOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun v => env "b" * ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) -
      (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v)) *
      ((FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) + (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v) +
        (FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, Section04_07_04.cos_sub_sin_zeros_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L (inverseFunctionDerivativeLaws_complexWithHeads E) hv.1 hv.2
      simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => rubi04_07_04Rule024CosOverSqrtSinClosedForm_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  simp only [rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule024CosOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.ne_zero_of_root_ne_zero h3 h4
  obtain ⟨h7, h8⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L ic h3 h4
  refine ⟨_, _, (((Section04_07_04.hasDerivAt_arcsin_cos_sub_sin L.fn ic (Section04_07_04.arcsin_defined_at_cos_sub_sin h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    (((IsLogarithmOn.complex_away_from_log_cut E).comp h8 h5).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (complexAwayFromLogCut E).root ((complexAwayFromLogCut E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (complexAwayFromLogCut E).sin (env "a" + env "b" * t) = s at *
    generalize (complexAwayFromLogCut E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨Section04_07_04.arcsin_defined_at_cos_sub_sin hv.1.1 (L.ne_zero_of_root_ne_zero hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

/-- `rubi04_07_04Rule025SinOverSqrtSinClosedForm` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_07_04Rule025SinOverSqrtSinClosedForm with
  id := rubi04_07_04Rule025SinOverSqrtSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.conditions rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.body
    rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := InterpretationLaws.complexWithHeads E
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule025SinOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun v => env "b" * ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) -
      (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v)) *
      ((FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) + (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v) +
        (FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, Section04_07_04.cos_sub_sin_zeros_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L (inverseFunctionDerivativeLaws_complexWithHeads E) hv.1 hv.2
      simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => rubi04_07_04Rule025SinOverSqrtSinClosedForm_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  simp only [rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule025SinOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.ne_zero_of_root_ne_zero h3 h4
  obtain ⟨h7, h8⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L ic h3 h4
  refine ⟨_, _, (((Section04_07_04.hasDerivAt_arcsin_cos_sub_sin L.fn ic (Section04_07_04.arcsin_defined_at_cos_sub_sin h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    ((((IsLogarithmOn.complex_away_from_log_cut E).comp h8 h5).const_mul (-1)).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (complexAwayFromLogCut E).root ((complexAwayFromLogCut E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (complexAwayFromLogCut E).sin (env "a" + env "b" * t) = s at *
    generalize (complexAwayFromLogCut E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨Section04_07_04.arcsin_defined_at_cos_sub_sin hv.1.1 (L.ne_zero_of_root_ne_zero hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

end

end OSR.Rubi
