module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.Sine
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.body (rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion])
  normalise [rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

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

theorem rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule017SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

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

theorem rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
