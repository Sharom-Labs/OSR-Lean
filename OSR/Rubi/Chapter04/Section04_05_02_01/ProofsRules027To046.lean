module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.Secant
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- The squared numerator and squared denominator are proportional by a parameter-only factor. -/
theorem Section04_05_02_01.cosecant_substitution_point_sq_eq {a b c d si co u v : ℝ} (det : b*c + -(a*d) ≠ 0)
    (ab : a^2 + -(b^2) = 0) (cd : c^2 + -(d^2) = 0)
    (circle : si^2+co^2=1) (hs : si ≠ 0)
    (hu : u^2=a+b*si⁻¹) (hv : v^2=c+d*si⁻¹) (hn : u*v ≠ 0) :
    co*si⁻¹ ≠ 0 ∧ (co*si⁻¹*(u*v)⁻¹)^2 = (-a*c)⁻¹ := by
  have ac : a*c + b*d = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*c+b*d) = 0 by grobner)).resolve_left det
  have ad : a*d + b*c = 0 := by
    apply (mul_eq_zero.mp (show (b*c + -(a*d))*(a*d+b*c) = 0 by grobner)).resolve_left det
  have key : (u*v)^2 = (-a*c)*(co*si⁻¹)^2 := by
    rw [mul_pow,hu,hv]
    field_simp [hs]
    grobner
  have pn : (u*v)^2 ≠ 0 := pow_ne_zero _ hn
  rw [key] at pn
  have nk : -a*c ≠ 0 := left_ne_zero_of_mul pn
  have nt : co*si⁻¹ ≠ 0 := by intro hz; simp [hz] at pn
  refine ⟨nt, ?_⟩
  rw [mul_pow, inv_pow, key, mul_inv_rev]
  have ha : a ≠ 0 := by intro hz; simp [hz] at nk
  have hc : c ≠ 0 := right_ne_zero_of_mul nk
  have hco : co ≠ 0 := left_ne_zero_of_mul nt
  field_simp [hc,ha,hco,hs]

noncomputable def rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment (env : String → ℝ) (w : ℝ) :=
  Real.sqrt (env "a" + env "b" * (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹) *
  Real.sqrt (env "c" + env "d" * (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹)

noncomputable def Section04_05_02_01.cotangentOfPhase (env : String → ℝ) (w : ℝ) :=
  Real.cos (Toolkit.ePlusFTimesValue env w) * (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹

theorem rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.Holds .real := by
  let r := rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r, rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r, rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting])
  have g2 := guards _ (show r.conditions[2]! ∈ r.conditions by simp [r, rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting])
  norm_num [r, rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1 g2
  have domains : ∀ᶠ w in 𝓝 t, Real.sin (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧ rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env w ≠ 0 ∧
      Section04_05_02_01.cotangentOfPhase env w ≠ 0 ∧ (Section04_05_02_01.cotangentOfPhase env w * (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env w)⁻¹)^2 = (-env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at hw
    obtain ⟨hn, hu, hv, hp⟩ : Real.sin (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧
        0 ≤ env "a" + env "b" * (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹ ∧
        0 ≤ env "c" + env "d" * (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹ ∧ rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env w ≠ 0 := by
      unfold rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment Toolkit.ePlusFTimesValue
      simp only [ne_eq, mul_eq_zero, not_or]
      tauto
    exact ⟨hn,hp,Section04_05_02_01.cosecant_substitution_point_sq_eq g0 g1 g2 (Real.sin_sq_add_cos_sq _) hn (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,rn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Section04_05_02_01.cotangentOfPhase env w * (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold Section04_05_02_01.cotangentOfPhase
      apply ContinuousAt.mul
      · unfold Toolkit.ePlusFTimesValue; fun_prop
      · exact (show ContinuousAt (fun w : ℝ => Real.sin (Toolkit.ePlusFTimesValue env w)) t by unfold Toolkit.ePlusFTimesValue; fun_prop).inv₀ sn
    · apply ContinuousAt.inv₀ _ rn
      unfold rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment
      have cs : ContinuousAt (fun w => (Real.sin (Toolkit.ePlusFTimesValue env w))⁻¹) t := by
        exact (show ContinuousAt (fun w : ℝ => Real.sin (Toolkit.ePlusFTimesValue env w)) t by unfold Toolkit.ePlusFTimesValue; fun_prop).inv₀ sn
      fun_prop
  have eq := Section04.locally_constant_of_square ct (mul_ne_zero cn (inv_ne_zero rn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    have hcn := hw.2.2.1
    have hsn := hw.1
    norm_num [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv, Toolkit.ePlusFTimesValue,Section04_05_02_01.cotangentOfPhase] at hcn hsn ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting])
    norm_num [r,rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting,eval,FieldInterpretation.real, Real.cot_eq_cos_div_sin, div_eq_mul_inv] at dΦ
    have dC : HasDerivAt (Φ "osrIntegral1") (Section04_05_02_01.cotangentOfPhase env t)⁻¹ t := by
      simpa [Section04_05_02_01.cotangentOfPhase,Toolkit.ePlusFTimesValue,mul_inv_rev] using dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc, assignmentWithIntegralValues] at hw ⊢
      tauto
    · have eqd : Section04_05_02_01.cotangentOfPhase env t * (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env t)⁻¹ * (Section04_05_02_01.cotangentOfPhase env t)⁻¹ = (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env t)⁻¹ := by field_simp [cn]
      have h := dC.const_mul (Section04_05_02_01.cotangentOfPhase env t * (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env t)⁻¹)
      rw [eqd] at h
      have feq : eval FieldInterpretation.real (Function.update env rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.x t) rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.body = (rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment env t)⁻¹ := by
        norm_num [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting,eval,FieldInterpretation.real,RealFunctions.csc,rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment,Toolkit.ePlusFTimesValue,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting, eval, FieldInterpretation.real, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          div_eq_mul_inv, assignmentWithIntegralValues, rubi04_05_02_01Rule036OneOverTwoSqrtsOfLinearInCscRewriting.sampleAssignment, Section04_05_02_01.cotangentOfPhase, Toolkit.ePlusFTimesValue, mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- `rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting`, stated through its shared definition. -/
def rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting : CalculusRule := { rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy with
  conditions := rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body (rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[2]! ∈ rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 g2 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (c + d * s) ^ 2 = c + d * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (c + d * s) = u at *
  generalize Real.sqrt (a + b * s) = v at *
  have hc : c ≠ 0 := by
    intro hz
    subst c
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate : CalculusRule :=
  { rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy with
    id := "integration.rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate"
    conditions := rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy.conditions ++ [_root_.OSR.Toolkit.conditionFIsZero, _root_.OSR.Toolkit.conditionCosineOfENonzero] }

theorem rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate.Holds .real := by
  intro env guards t source
  have gf := guards _root_.OSR.Toolkit.conditionFIsZero (by simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate])
  have gc := guards _root_.OSR.Toolkit.conditionCosineOfENonzero (by simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate])
  norm_num [_root_.OSR.Toolkit.conditionFIsZero,_root_.OSR.Toolkit.conditionCosineOfENonzero,Condition.Holds, Defined, eval, FieldInterpretation.real] at gf gc
  have dom := source.self_of_nhds
  norm_num [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,Defined,eval,FieldInterpretation.real,gf,RealFunctions.csc] at dom
  have sn : Real.sin (env "e") ≠ 0 := by tauto
  have ct : Real.cot (env "e") ≠ 0 := by rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero gc sn
  constructor
  · intro j hj
    simp only [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    exact Eventually.of_forall fun w => by
      norm_num [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,Defined,eval,FieldInterpretation.real,gf,sn]
  · intro Φ hΦ
    have dΦ := hΦ rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate.integrals[0]! (by simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy])
    norm_num [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,eval,FieldInterpretation.real,gf] at dΦ
    constructor
    · apply Eventually.of_forall
      intro w
      norm_num [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,Defined,eval,FieldInterpretation.real,RealFunctions.csc,assignmentWithIntegralValues,gf,ct,sn]
      tauto
    · let k := Real.sqrt (env "a"+env "b"*(Real.sin (env "e"))⁻¹) *
        Real.sqrt (env "c"+env "d"*(Real.sin (env "e"))⁻¹)
      have hd := dΦ.const_mul (k * (Real.cot (env "e"))⁻¹)
      have he : k * (Real.cot (env "e"))⁻¹ * Real.cot (env "e") = k := by field_simp [ct]
      rw [he] at hd
      simpa [k,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate,rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,eval,FieldInterpretation.real,RealFunctions.csc,assignmentWithIntegralValues,gf] using hd

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy_holds_real_integer_exponents : rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have gm := guards _ (show rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.conditions[1]! ∈ rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.conditions by simp [rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy])
  have gn := guards _ (show rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.conditions[2]! ∈ rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.conditions by simp [rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy])
  normalise [rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy,Condition.Holds, Defined, eval, FieldInterpretation.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq_some_iff _ _).mpr (by rw [(intValue?_eq_some_iff _ _).mp hi,(intValue?_eq_some_iff _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  normalise [rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "e"+env "f"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := Toolkit.add_mul_inv_eq_add_mul_div a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring

end

section
open Calculus

def rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting : CalculusRule := { rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy with
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression
    "m")), (Condition.int (Toolkit.variableExpression "n")), (.ge (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.integerExpression (-2))), (.ge (Toolkit.integerExpression 0) (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")))] }

end

section
open OSR OSR.Calculus

/-- The effective bounds entry retains the recovered entry's guard prefix and
adds an upper bound on the sum of the exponents. -/
theorem rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.Holds .real := by
  intro env guards
  apply rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy_holds_real_integer_exponents env
  intro guard member
  apply guards guard
  change guard ∈ rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy.conditions ++ [_]
  exact List.mem_append_left _ member

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 13770
  description := "RUBI 4.5.2.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:28" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#28"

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.conditions rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.body rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.result rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.integrals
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
  have hn4 : FieldInterpretation.real.toInt? (4 : ℝ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 4
  have hn5 : FieldInterpretation.real.toInt? (5 : ℝ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 5
  have hn6 : FieldInterpretation.real.toInt? (6 : ℝ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 6
  have hn7 : FieldInterpretation.real.toInt? (7 : ℝ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 7
  have hn8 : FieldInterpretation.real.toInt? (8 : ℝ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 8
  have hmm3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-3)
  have hmm4 : FieldInterpretation.real.toInt? (-4 : ℝ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-4)
  have hmm5 : FieldInterpretation.real.toInt? (-5 : ℝ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-5)
  have hmm6 : FieldInterpretation.real.toInt? (-6 : ℝ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-6)
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, FieldInterpretation.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, FieldInterpretation.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, FieldInterpretation.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, FieldInterpretation.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, FieldInterpretation.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, FieldInterpretation.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, FieldInterpretation.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, FieldInterpretation.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, FieldInterpretation.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, FieldInterpretation.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, FieldInterpretation.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, FieldInterpretation.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, FieldInterpretation.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, FieldInterpretation.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, FieldInterpretation.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, FieldInterpretation.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, FieldInterpretation.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, FieldInterpretation.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, Defined, eval,
      hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [DerivativeLaws.real, droot, fcsc, Real.sqrt_eq_zero', rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [DerivativeLaws.real, droot, fcsc, Real.sqrt_eq_zero', rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, dcsc, fcsc, drootD, hiv2, Real.sqrt_eq_zero', rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, fcsc, rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate, eval, hm1]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.1 #43: rewriting as the same integral. -/
theorem rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.conditions
      rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.body rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.result
      rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated_holds_real : rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated_holds_complex : rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule044TwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.2.1 #44: pulling the integer power through. -/
theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.conditions
      rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.body rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.result
      rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have e2 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      d * I.cos (e + f * x) = d * (I.fn .sec (e + f * x))⁻¹ := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h5] with x c0 h2x h5x
      first
        | (rw [e2 x c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [e2 t c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .sec (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting_holds_real : rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting_holds_complex : rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.5.2.1 #45: pulling the integer power through. -/
theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.conditions
      rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.body rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.result
      rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d * I.sin (e + f * x) = d * (I.fn .csc (e + f * x))⁻¹ := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h5] with x s0 h2x h5x
      first
        | (rw [e2 x s0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .csc (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting_holds_real : rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting_holds_complex : rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  replace H10 := H10.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H10 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H10
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn2 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H12 (by linear_combination h)
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (hn2)
  refine ⟨⟨⟨H11, ⟨H11, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, H11, ⟨⟨H11, hr1⟩, H11⟩,
      hn3⟩, ⟨mul_ne_zero (H7) (H8), mul_ne_zero (H7) (H8)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule027ThreeHalvesPowerOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.conditions rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.body
        rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.result rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨H10, H9⟩, hn1⟩, H10, ⟨⟨H10, H9⟩, H10⟩, H11⟩, ⟨H6, H6⟩, ?_⟩
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H11 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_real : rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_complex : rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.conditions rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.body rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.result rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  replace H11 := H11.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H11 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) 1 H11
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H12 ⊢
  refine ⟨⟨⟨⟨H10, H9⟩, ⟨H10, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))⟩, ⟨H10, H10, H9⟩, ⟨H10,
      Or.inr hp1.1⟩, H12⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H11))
  have hx2 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule038SqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H10 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H9, ⟨H9, H8⟩, hn1⟩, ⟨H9, H9, H8⟩, H9, hn4⟩, ⟨mul_ne_zero (H5) (H1), mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hs1 := L.root_sq _ H8
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : b * c + -1 * (-(b * X1) + X2 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule028OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.body)
      rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.result rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  refine ⟨⟨⟨⟨H11, H10⟩, ⟨H11, H12⟩, (L.root_ne_zero H12 H8)⟩, ⟨H11, H11, H10⟩, ⟨H11, H12⟩, (L.root_ne_zero H12 H8)⟩, ?_⟩
  have hx1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H12 H8)
  have hs1 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(X1 * d) + X3 ^ 2) + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

/-- The zeros of `c + d csc (e + f x)` are isolated, unless this is 0 for all `x`. -/
theorem rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_excluded_points_isolated (C : TrigAndExpLaws I) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.conditions rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.body rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.excluded := by
  intro env hcs t hF e he
  obtain rfl := List.mem_singleton.1 he
  have h1 := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have h2 := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and, Int.cast_zero, ne_eq] at h1 h2
  have hs : ∀ᶠ v in 𝓝[≠] t, I.fnDefined .csc (env "e" + env "f" * v) :=
    (hF.mono fun v hv => by
      simp [rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion, DefinedWithPowers, evalWithPowers] at hv; tauto).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * I.fn .csc (env "e" + env "f" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact .of_forall fun v => by rw [hd, zero_mul, add_zero]; tauto
    by_cases hf : env "f" = 0
    · exact .of_forall fun v => by rw [hf, zero_mul, add_zero]; tauto
    by_cases hc : env "c" = 0
    · filter_upwards [hs] with v hv
      rw [hc, zero_add]
      exact mul_ne_zero hd (C.csc_ne_zero hv)
    filter_upwards [C.eventually_add_mul_sin_linear_ne_zero (env "d") (env "e") hc hf t, C.eventually_sin_linear_ne_zero (env "e") hf t]
      with v hv hv'
    exact C.add_mul_csc_ne_zero_of_sin hv' hv
  filter_upwards [h, hs] with v hv hv'
  exact ⟨by simpa [DefinedWithPowers, evalWithPowers] using hv', by simpa [evalWithPowers] using hv⟩

theorem rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.heads rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.heads], fun E _ => ⟨rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_excluded_points_isolated (TrigAndExpLaws.realWithHeads E),
    (rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.heads rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion.heads], fun E _ => ⟨rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_excluded_points_isolated (TrigAndExpLaws.complexWithHeads E),
    (rubi04_05_02_01Rule031TwoSqrtsOfLinearInCscExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.conditions rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.body rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.result rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have H2 := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11⟩ := hF
  have hn1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  refine ⟨⟨⟨⟨H9, H8⟩, ⟨H9, H10⟩, hn1⟩, H9, ⟨⟨H9, H8⟩, H9, H10⟩, H11⟩, ⟨H2, H2⟩, ?_⟩
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (c + d * I.fn .csc (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H8
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5, H6⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H11 H12
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H5 hn4 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hn6)) (H12)
  refine ⟨⟨⟨⟨H10, H11⟩, ⟨H10, H9⟩, (L.root_ne_zero H9 hn6)⟩, H10, ⟨⟨H10, H9⟩, H10, H11⟩, hn8⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn6)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body (rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[2]! ∈ rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g3 := guards _ (show rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, rubi04_05_02_01Rule034SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hc : c ≠ 0 := g2
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopy, rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate]) (by simp)
    rubi04_05_02_01Rule029OneOverProductOfSqrtOfLinearInCscAndLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents

