module

public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.ProofsVersion4_16Rule001CubicPowerSubstitution
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules001To026ByRewriting
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules034To039OfTwoFunctionPowersByRewriting
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules052To055OfFunctionByRewriting
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules056To057OfFunctionAndPowerOfQuotientOfBinomialByBinomialByRewriting
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To031WithSqrtOfSumWithSqrtQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules048To053WithPowersOfLinearAndCubicBinomialByExpansion
public import OSRTest.Witnesses.Applies
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous algebraic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (hd : Defined I env Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,toInt_neg_one,zero] at hd

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (hd : Defined I env Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,toInt_neg_one,zero] at hd

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "verifyPoint" "(" tac:tactic ")" : tactic =>
  `(tactic| ($tac <;> first | assumption | positivity | (repeat' apply And.intro <;> first | assumption | positivity)))

theorem _root_.OSR.Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate env (-1) := by
  let env : String → ℝ := fun s => if s="b" ∨ s="c" then 3 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])
  · filter_upwards with v
    verifyPoint (norm_num [Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])

theorem _root_.OSR.Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate env 2 := by
  let env : String → ℝ := fun s => if s="c" then -1 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some 3 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · verifyPoint (norm_num [Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io])
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with v hv
    have vpos : 0<v := by linarith
    have mq : 0< -1 + v^2 := by nlinarith [sq_nonneg (v-1)]
    have sr := Real.sqrt_pos.mpr mq
    norm_num [Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,i2,i3,im,io]
    have ge : 1≤|v| := by rw [abs_of_pos vpos]; exact hv.le
    exact ⟨⟨ge,by positivity⟩,ge,vpos.ne',sr.ne'⟩

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" _ _ _ _
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have h3 : intValue? (3 : ℝ) = some 3 := by simpa using intValue?_intCast (α := ℝ) 3
  have hm : intValue? (-1 : ℝ) = some (-1) := by simpa using intValue?_intCast (α := ℝ) (-1)
  have hh := hc
  simp [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, h3] at hh
  obtain ⟨hn, hd⟩ := hh
  simp [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hm, h2, h3] at hF
  have hpos := cubic_radicand_pos (c := env "c") (d := env "d") (by simpa [sub_eq_add_neg] using hn)
    hF.1
  have hposN : ∀ᶠ w in 𝓝 t, 0 < env "a" + env "b" * w^3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 3)))).mem_nhds hpos
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> filter_upwards [hF.2, hposN] with w hw hp <;>
      simp [Defined, eval, FieldInterpretation.real, hm, h2, h3, hw, hp.le, Real.sqrt_ne_zero'.mpr hp]
  · exact Eventually.of_forall fun w => by
      simp [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, h3, hm, hd]
  · simp only [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2', h3'⟩ := hΦ
    simp [Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, h2, h3, hm] at h1 h2' h3' ⊢
    apply (((h1.const_mul _).add (h2'.const_mul _)).add (h3'.const_mul _)).congr_deriv
    have hL := hF.2.self_of_nhds
    have hS := Real.sq_sqrt hpos.le
    field_simp [hd, hL, Real.sqrt_ne_zero'.mpr hpos]
    linear_combination (norm := ring1) -(env "d"^3) * hS

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting := by
  let sample := fun _:String => (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 1+z≠0 :=
    (show ContinuousAt (fun z:K => 1+z) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,hz] 
  · projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting := Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting := Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate := Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate := Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting := by
  let sample := fun s:String => if s="a" ∨ s="n" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting := Rubi.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting := Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting := Rubi.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting := Rubi.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="b1" ∨ s="b2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting := Rubi.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting := Rubi.rubi01_04_01Rule046FourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting := by
  let sample := fun _:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting := Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting := Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting := Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting := Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="c" then -2 else if s="a" then 2 else if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting := by
  let sample := fun s:String => if s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting := Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting := Rubi.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting := by
  let sample := fun s:String => if s="v" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting := Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting := Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate := Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting := Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting := Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate,Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate := Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting := Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate := by
  let sample := fun s:String => if s="m" then -1 else if s="b" then 1 else if s="A" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate,Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate := Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

end

end OSR.Toolkit
