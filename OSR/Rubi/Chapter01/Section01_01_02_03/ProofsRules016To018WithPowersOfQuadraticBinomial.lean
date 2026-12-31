module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.QuadraticBinomialRuleCopies
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsOfBalancedQuadraticsWithoutInterceptDivision
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsQuadraticInterceptCoverage
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

/-- Native real powers admit a nonzero integrand near 1 for the given
fractional exponent. The printed primitive divides by a*c=0. -/
theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm_real_counterexample_numbers :
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let d : ℝ := 0
    let p : ℝ := -(3/2)
    let q : ℝ := -1
    b*c-a*d≠0 ∧ 2*(p+q+2)+1=0 ∧ a*d*(p+1)+b*c*(q+1)=0 ∧
      (∀ᶠ z : ℝ in 𝓝 1, 0<(a+b*z^2)^p * (c+d*z^2)^q) ∧ a*c=0 := by
  norm_num
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
  positivity

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.conditions rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.body rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.result := by
  intro env gs t source
  have zd := gs rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.conditions[0] (by exact List.getElem_mem ..)
  have rel := gs rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.conditions[1] (by exact List.getElem_mem ..)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  project [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Condition.Holds,Defined,eval,im,two] at zd rel
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases h : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      project [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,h,two] at atT
    | some j => exact ⟨j,rfl⟩
  have pj := (I.toInt?_eq _ _).1 hj
  have jm : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq _ _).2 (by rw [pj];push_cast;ring)
  have eqn : env "a"*env "d"=env "b"*env "c"*(2*(j:K)+3) := by rw [←pj];linear_combination rel
  have an : env "a" ≠ 0 := by
    intro ha
    have bc : env "b"*env "c"≠0 := by simpa [ha] using zd
    have product : env "b"*env "c"*(2*(j:K)+3)=0 := by simpa [ha] using eqn.symm
    have odd := (mul_eq_zero.mp product).resolve_left bc
    have parity : (2*j+3:ℤ)=0 := by apply (Int.cast_injective (α:=K));push_cast;exact odd
    omega
  constructor
  · filter_upwards [source] with z sz
    project [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,im,two,hj,jm,an] at sz ⊢
    grind
  · have st := source.self_of_nhds
    project [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,im,two,hj,jm] at st ⊢
    exact Toolkit.hasDerivAt_mul_quadratic_zpow_of_coefficient_relation _ _ _ _ _ _ an eqn (by grind)

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.Holds .real := by
  show rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.Holds .real
  exact rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_holds_of_laws_integer_exponents _

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.Holds .complex := by
  show rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.Holds .complex
  exact rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #33: raising `p` by 1. -/
theorem rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.conditions
      rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.body
        rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.result
      rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2, hn3, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2) hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  have hk : b * d * (2 * (p + q + 2) + 1) = 0 := by
    simpa only [mul_eq_zero] using hk1
  linear_combination -(W3 * W4 * t ^ 2 * (a + b * t ^ 2)) * hk

theorem rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real
  :=
  rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #16: at `a = d = 0`, `b = c = 1`, `p = -3/2`, `q = -1` and `x = 1` the integrand is a
power of `1`, but the result divides by `a c`. -/
theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm_not_holds_real : ¬rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.HoldsOffAllCuts .real
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.body := by
    simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_pos_near_one.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  show ¬rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.HoldsOffAllCuts .complex
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else if
    s = "q" then -1 else 1
  have hcs : ∀ c ∈ rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy.body := by
    simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_mem_slitPlane_near_one.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

/-- 1.1.2.3 #18: the same constants. -/
theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.HoldsOffAllCuts .real
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.body := by
    simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_pos_near_one.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  show ¬rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.HoldsOffAllCuts .complex
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" then 0 else if s = "p" then -3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy.body := by
    simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    exact ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_mem_slitPlane_near_one.mono fun x h => Or.inl h⟩,
      Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

end

end OSR.Rubi
