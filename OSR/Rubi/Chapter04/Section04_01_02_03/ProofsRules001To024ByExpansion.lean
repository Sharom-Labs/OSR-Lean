module

public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.General
public import OSR.Toolkit.Sine
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_01_02_03.sqrt_quotient_over_sine_identity (a b c d s : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (_g1 : a ^ 2 + -b ^ 2 = 0)
    (g2 : b * c + a * d = 0)
    (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0)
    : ¬c = 0 ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬s = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = -(d * (c)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹)) + (c)⁻¹ * (√(a + b * s) * √(c + d * s) * (s)⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.body (rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions[2]! ∈ rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion])
  norm_num [rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact Section04_01_02_03.sqrt_quotient_over_sine_identity _ _ _ _ _ g0 g1 g2 hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def _root_.OSR.Toolkit.conditionFNonzeroOrLinearInSineOfENonzero : Condition :=
  .or (.ne (.var "f") (.int 0))
    (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))

theorem Section04_01_02_03.sqrt_quotients_of_sine_identity (a b c d s : ℝ) (hc : c ≠ 0) (hw : 0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬s = 0 ∧ ¬√(c + d * s) = 0) (hp : 0 < a+b*s) : ¬c = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬s = 0 ∧ ¬√(a + b * s) = 0) ∧ √(a + b * s) * ((√(c + d * s))⁻¹ * (s)⁻¹) = (b * c + -(a * d)) * (c)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + a * (c)⁻¹ * (√(c + d * s) * ((√(a + b * s))⁻¹ * (s)⁻¹)) := by
  casesm* _ ∧ _
  have un := Real.sqrt_ne_zero'.2 hp
  have hu := Real.sq_sqrt hp.le
  generalize √(a+b*s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c+d*s by assumption)
  generalize √(c+d*s) = v at *
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.Holds .real := by
  let R := rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral R.body (R.integrals[0]!).2 (R.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand R.result)
    (Toolkit.leftFactorOfSecondSummand R.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show R.conditions[0]! ∈ R.conditions by simp [rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, R])
  have g2 := guards _ (show R.conditions[2]! ∈ R.conditions by simp [rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, R])
  have g3 := guards _ (show R.conditions[1]! ∈ R.conditions by simp [rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, R])
  have hw := source.self_of_nhds
  norm_num [R,rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion,rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion,_root_.OSR.Toolkit.conditionFNonzeroOrLinearInSineOfENonzero,Toolkit.leftFactorOfFirstSummand,Toolkit.leftFactorOfSecondSummand,Condition.Holds,Defined,eval,FieldInterpretation.real] at hw g1 g2 g3 ⊢
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * Real.sin (env "e" + env "f"*w) := by
    filter_upwards [source] with v hv
    norm_num [R,rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion,rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, Defined,eval,FieldInterpretation.real] at hv
    tauto
  exact Section04_01_02_03.sqrt_quotients_of_sine_identity _ _ _ _ _ g2 hw (Toolkit.sine_radicand_pos g1 g3 near)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- `rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting`, stated through its shared definition. -/
def rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting : CalculusRule := { rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy with
  conditions := rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.Holds .real := by
  let r := rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting])
  norm_num [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1 g2
  have ad : env "b"*env "c" + env "a"*env "d" = 0 := by
    apply (mul_eq_zero.mp (show (env "b"*env "c" + -(env "a"*env "d")) *
      (env "b"*env "c" + env "a"*env "d") = 0 by grobner)).resolve_left g0
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧ Section04_01_02.productOfSqrtsOfLinearInSin env w ≠ 0 ∧ Real.cos (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧
      (Real.cos (Toolkit.ePlusFTimesValue env w) * (Section04_01_02.productOfSqrtsOfLinearInSin env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : Real.sin (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * Real.sin (Toolkit.ePlusFTimesValue env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (Toolkit.ePlusFTimesValue env w) ∧ Section04_01_02.productOfSqrtsOfLinearInSin env w ≠ 0 := by
      unfold Section04_01_02.productOfSqrtsOfLinearInSin Toolkit.ePlusFTimesValue
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,Section04_01_02.sine_substitution_point_sq_eq g1 ad (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (Toolkit.ePlusFTimesValue env w) * (Section04_01_02.productOfSqrtsOfLinearInSin env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold Toolkit.ePlusFTimesValue; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold Section04_01_02.productOfSqrtsOfLinearInSin Toolkit.ePlusFTimesValue; fun_prop
  have eq := Section04.locally_constant_of_square ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,Defined,eval,FieldInterpretation.real,Toolkit.ePlusFTimesValue] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting])
    norm_num [r,rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.sin (Toolkit.ePlusFTimesValue env t))⁻¹ * (Real.cos (Toolkit.ePlusFTimesValue env t))⁻¹) t := by simpa [Toolkit.ePlusFTimesValue,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (Toolkit.ePlusFTimesValue env t) * (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹)
      have hd : (Real.cos (Toolkit.ePlusFTimesValue env t) * (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹)*((Real.sin (Toolkit.ePlusFTimesValue env t))⁻¹ * (Real.cos (Toolkit.ePlusFTimesValue env t))⁻¹) = (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹ * (Real.sin (Toolkit.ePlusFTimesValue env t))⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval FieldInterpretation.real (Function.update env rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.x t) rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.body = (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹ * (Real.sin (Toolkit.ePlusFTimesValue env t))⁻¹ := by
        norm_num [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real,Section04_01_02.productOfSqrtsOfLinearInSin,Toolkit.ePlusFTimesValue,mul_inv_rev]
        ring
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,Section04_01_02.productOfSqrtsOfLinearInSin,Toolkit.ePlusFTimesValue,mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate : CalculusRule :=
  { rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy with
    id := "integration.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate"
    conditions := rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy.conditions ++ [_root_.OSR.Toolkit.conditionFIsZero, _root_.OSR.Toolkit.conditionCosineOfENonzero] }

theorem rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate.Holds .real := by
  intro env guards t source
  have gf := guards _root_.OSR.Toolkit.conditionFIsZero (by simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate])
  have gc := guards _root_.OSR.Toolkit.conditionCosineOfENonzero (by simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate])
  norm_num [_root_.OSR.Toolkit.conditionFIsZero,_root_.OSR.Toolkit.conditionCosineOfENonzero,Condition.Holds, Defined, eval, FieldInterpretation.real] at gf gc
  have dom := source.self_of_nhds
  norm_num [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Defined,eval,FieldInterpretation.real,gf,RealFunctions.csc] at dom
  have sn : Real.sin (env "e") ≠ 0 := by tauto
  constructor
  · intro j hj
    simp only [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    exact Eventually.of_forall fun w => by
      norm_num [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Defined,eval,FieldInterpretation.real,gf,sn]
  · intro Φ hΦ
    have dΦ := hΦ rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate.integrals[0]! (by simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy])
    norm_num [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,eval,FieldInterpretation.real,gf] at dΦ
    constructor
    · apply Eventually.of_forall
      intro w
      norm_num [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,Defined,eval,FieldInterpretation.real,RealFunctions.csc,assignmentWithIntegralValues,gf,gc,sn]
      tauto
    · let k := Real.sqrt (env "a"+env "b"*Real.sin (env "e")) *
        Real.sqrt (env "c"+env "d"*Real.sin (env "e"))
      have hd := dΦ.const_mul (k * (Real.cos (env "e"))⁻¹)
      have he : k * (Real.cos (env "e"))⁻¹ * Real.cot (env "e") = k * (Real.sin (env "e"))⁻¹ := by
        rw [Real.cot_eq_cos_div_sin]; field_simp [gc,sn]
      rw [he] at hd
      simpa [k,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate,rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,eval,FieldInterpretation.real,assignmentWithIntegralValues,gf] using hd

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 13548
  description := "RUBI 4.1.2.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:14" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.body rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0))]
  priority := 13796
  description := "RUBI 4.1.2.3 #8"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#8"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.body (rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.integrals[0]!).2 (rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[1]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[2]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions[3]! ∈ rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*Real.sin (env "e") ≠ 0 := by tauto
  have pos := Toolkit.sine_radicand_pos g1 guard nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*Real.sin (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*Real.sin (env "e"+env "f"*v)) t := by
      fun_prop
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, im]
    generalize Real.sin (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "g" * (Real.sin ((env "e" + (env "f" * w))))))
  have sq1 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.body (rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.body rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate, eval, hm1]
    field_simp
    ring1

end

section
open OSR OSR.Toolkit

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.Holds .real := by
  show rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerateCopy.Holds .real
  exact rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution.heads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int_of_sub_half_int (by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 3) rfl)))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.1.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_comm (√(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v))), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · skip
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (B * M * T) * t - (B * M * T * env "a" * A) * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.conditions rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.body
        rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.result rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn2 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by
      linear_combination (I.sin (e + f * x) * (c + d * I.sin (e + f * x))) * h)
  have hn3 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root
        (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H9 (by
      linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn5 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root
        (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (hn2) (hn4)
  refine ⟨⟨⟨H8, hn3⟩, H8, hn5⟩, ⟨H6, H6⟩, ?_⟩
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_real : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m,
      env "c" = c, env "d" = d, env "n" = n at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : c + d * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, hq3, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : p = (-1) * 2 * (k1 : 𝕜) := by linear_combination hq3
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.sin (e + f * x) ^ (-(2 * k1)) = ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (-1) * 2 * (k1 : 𝕜)) (r := ((I.sin
      (e + f * x) ^ k1) ^ 2)⁻¹) (-(2 * k1)) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hz2 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = I.cos
        (e + f * x) * (-(a ^ 2 * I.cos (e + f * x) * d) / (b * (a + b * I.sin (e + f * x)))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * (b ^ k1)⁻¹ * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ =
          (-1 : 𝕜) * d * a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * b ^ (-1 : ℤ) * (a + b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul a, ← zpow_mul
            (I.cos (e + f * x)), ← zpow_mul b, ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4, hz5])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H6)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz4])
  have hn2 : I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ ≠ 0 := by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = (I.sin (e + f * x)) / (I.cos
        (e + f * x)) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H9)) (hn1)
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := (-1) * 2 * (k1 : 𝕜))
      (r := ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ * (I.cos (e + f * x) ^ k1) ^ 2) (-(2 * k1)) (hn2)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow,
            ← zpow_mul (I.cos (e + f * x)), show (-1 : ℤ) *
            (-(2 * k1)) = 2 * k1 by ring, hz1, hz3])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ := hz5
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ hn1), hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  ring

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne_zero H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.conditions rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.body rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.result rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination g * h)
  have hn3 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)
  refine ⟨⟨⟨H9, H8, (L.root_ne_zero H8 hn3)⟩, H9, H8, hn5⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_real : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.conditions rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.body rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.result rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne_zero H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.conditions rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.body rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.result rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (H12)
  refine ⟨⟨⟨H10, H11, (L.root_ne_zero H11 hn5)⟩, H10, H11, hn7⟩, ⟨H9, H9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_real : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : 0 ^ 2 - g ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - g ^ 2 = (-1) * g ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined 0 g e f x (H3.imp id fun h => by rw [zero_add]; exact mul_ne_zero H2 h) hn2
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination g * h)
  have hn4 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn3)
  have hn5 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H8 hn4))
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hn7 : I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (g * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn4)) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hn5⟩, H9, H8, hn7⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn4)
  have hn8 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule009SqrtSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.body rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.result rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "c" = c, env "d" = d at *
  obtain ⟨H2, H6, H7, H8⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H6 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H11 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H7) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn5)) ((L.root_ne_zero H11 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination I.root (g * I.sin (e + f * x)) 2 * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn5)) (hn12)
  refine ⟨⟨⟨⟨H11, H10⟩, hn11⟩, H11, H10, hn13⟩, ⟨H8, mul_ne_zero (H8) (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H11
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (g * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H5, H8⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H10 hn6
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination g * h)
  have hn10 : g * I.sin (e + f * x) ≠ 0 := by
    rw [show g * I.sin (e + f * x) = g * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H4) (hn8)
  have hn11 : I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (g * I.sin (e + f * x)) 2 * I.root (a + b * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero H10 hn10))
  have hn12 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H12 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * I.root (g * I.sin (e + f * x)) 2) * h)
  have hn13 : I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) = I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (hn12)
  refine ⟨⟨⟨⟨H10, H11⟩, hn11⟩, H10, H11, hn13⟩, ⟨H8, mul_ne_zero (H8) (H4)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hx2 : I.root (g * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn10)
  have hn14 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn12 (by linear_combination h)
  have hs1 := L.root_sq _ H10
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule012OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.body)
      rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.result rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hn2 : I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne_zero H9 H7))
  refine ⟨⟨⟨H8, H9, (L.root_ne_zero H9 H7)⟩, H8, H9, hn2⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H7)
  have hs1 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * X1) + X3 ^ 2) + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

/-- The zeros of `c + d sin (e + f x)` are isolated, unless this is 0 for all `x`. -/
theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (C : TrigAndExpLaws I) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.conditions rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.body rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.excluded := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h1 := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have h2 := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and, Int.cast_zero, ne_eq] at h1 h2
  have h : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * I.sin (env "e" + env "f" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact .of_forall fun v => by rw [hd, zero_mul, add_zero]; tauto
    by_cases hf : env "f" = 0
    · exact .of_forall fun v => by rw [hf, zero_mul, add_zero]; tauto
    exact C.eventually_add_mul_sin_linear_ne_zero _ _ hd hf t
  refine h.mono fun v hv => ⟨by simp [DefinedWithPowers], ?_⟩
  simpa [evalWithPowers] using hv

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads], fun E _ => ⟨rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (TrigAndExpLaws.realWithHeads E),
    (rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads], fun E _ => ⟨rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (TrigAndExpLaws.complexWithHeads E),
    (rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn2 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) * h)
  have hn4 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H8 (by linear_combination (I.sin (e + f * x) * (c + d * I.sin (e + f * x))) * h)
  have hn5 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn3) (hn4)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn5⟩, ⟨mul_ne_zero (H5) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * c + -1 * (-(b * X1) + X2 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.body rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.result rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination I.sin (e + f * x) * h)
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn5)) (hn6)
  have hn8 : I.sin (e + f * x) ≠ 0 := fun h => H10 (by linear_combination I.root (c + d * I.sin (e + f * x)) 2 * h)
  have hn9 : I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn8) ((L.root_ne_zero H8 hn5))
  refine ⟨⟨⟨⟨H8, H9⟩, hn7⟩, H9, H8, hn9⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn5)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.conditions rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.body rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.result rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H3 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2) * h)
  have hn2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2) * h)
  have hn3 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2) * h)
  have hn5 : I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (hn4) (hn2)
  refine ⟨⟨⟨⟨H7, H8⟩, hn3⟩, H7, H8, hn5⟩, ⟨H3, H3⟩, ?_⟩
  have hs1 := L.root_sq _ H7
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_real : rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.body rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.result rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.sin (e + f * x) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H7, hn1⟩, H7, hn4⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.Holds .real := by
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    simpa [Condition.Holds, Defined, eval] using g
  have i1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  let u (w : ℝ) := Real.sin (env "e" + env "f" * w)
  let q (w : ℝ) := env "a" + env "b"*u w
  let v (w : ℝ) := env "c" + env "d"*u w
  have near : ∀ᶠ w in 𝓝 t, 0 ≤ q w ∧ u w ≠ 0 ∧ v w ≠ 0 := by
    normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2] at source
    exact source.1.and (source.2.1.and source.2.2)
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro j hj
    simp only [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [near] with w hw
      normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2]
    · exact ⟨hw.1,hw.2.1⟩
    · exact ⟨hw.1,hw.2.2⟩
  · have s1 := slopes _ (show rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals[0]! ∈ rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    have s2 := slopes _ (show rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals[1]! ∈ rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.integrals by simp [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion,rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
    normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, i1, i2] at s1 s2
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hc, i1, i2]
    · normalise [rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, i1, i2]
      have ht := near.self_of_nhds
      convert (s1.const_mul (env "c")⁻¹).add (s2.const_mul (-env "d"*(env "c")⁻¹)) using 1
      · funext y
        dsimp
        ring
      · change Real.sqrt (q t)*((v t)⁻¹*(u t)⁻¹) = _
        change _ = (env "c")⁻¹*(Real.sqrt (q t)*(u t)⁻¹) +
          (-env "d"*(env "c")⁻¹)*(Real.sqrt (q t)*(v t)⁻¹)
        field_simp [hc, ht.2.1, ht.2.2]
        dsimp [v]
        ring



end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopy, rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_03Rule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.var "e")))) (.int 0)))]
    (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion, rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real_integer_exponents

