module

public import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules008To009WithPowersOfQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.IntegerExponentFromDomain -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section01_01_02_01.rule009_nondegenerate_applies_at_one_with_nonzero_integrand : Toolkit.RealRuleAppliesAtOneWithNonzeroIntegrand rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have m2 : intValue? (-2:ℝ)=some (-2) := by simpa using Toolkit.intValue_real_intCast (-2)
  refine ⟨Toolkit.sampleWithBOneAndGivenAP 1 (-2),?_,?_,?_⟩
  · projectNum [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,intValue?_eq_some_iff]
    exact Or.inl ⟨-8,by norm_num⟩
  · filter_upwards with v
    projectNum [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,two,m2]
    positivity
  · projectNum [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,two,m2]

end

section
open OSR OSR.Calculus Filter Topology

theorem Section01_01_02_01.hasDerivAt_quadratic_power_lowering_reduction (a b t : ℝ) (j : ℤ) (pos : 0<j) (F : ℝ → ℝ)
    (sl : HasDerivAt F ((a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z*(a+b*z^2)^j*(2*(j:ℝ)+1)⁻¹ + (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹)*F z)
      ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow j Q (Or.inr (by omega))).comp t quad
  have der := (((hasDerivAt_id' t).mul powD).mul_const (2*(j:ℝ)+1)⁻¹).add
    (sl.const_mul (2*a*(j:ℝ)*(2*(j:ℝ)+1)⁻¹))
  apply der.congr_deriv
  simp only [one_mul, Nat.reduceSub, pow_one, mul_one]
  have nj : (0:ℝ)<(j:ℝ) := by exact_mod_cast pos
  have den : (2*(j:ℝ)+1)≠0 := by positivity
  have prev : Q^(j-1)*Q=Q^j := by
    by_cases hz : Q=0
    · simp [hz,zero_zpow j pos.ne']
    · rw [← zpow_add_one₀ hz]; simp
  change (Q^j+t*((j:ℝ)*Q^(j-1)*(b*(2*t))))*_ + _*Q^(j-1)=Q^j
  field_simp [den]
  dsimp [Q] at prev ⊢
  linear_combination 2*(j:ℝ)*prev

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_01_02_01Rule005QuadraticBinomialPowerReduction.Holds .real := by
  show rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.Holds .real
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  obtain ⟨j,hj⟩ := Section01_01_02_01.exists_int_p_of_integrand_eventually_defined env t source
  have pj := (intValue?_eq_some_iff _ _).1 hj
  have g := gs rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real] at g
  have sign : 0<j := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by rw [pj];push_cast;ring)
  have den : (2*env "p"+1)≠0 := by linarith
  have jn : ¬j-1<0 := by omega
  have j0 : ¬j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,jn,j0] at hv ⊢
  · intro Φ slopes
    have sl := slopes rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,den,j0,jn] at hv ⊢
    · have st := source.self_of_nhds
      project [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,j0] at st ⊢
      have der := Section01_01_02_01.hasDerivAt_quadratic_power_lowering_reduction (env "a") (env "b") t j sign (Φ "I1") sl
      simpa [pj] using der

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: rewriting as the same integral. -/
theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.body rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.1 #5: lowering the exponent of `a + b x^2`. -/
theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.conditions rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.body
      rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.result rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -⟩ := hcs
  obtain ⟨-, h2, -⟩ := (signs p).1 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨hF.mono fun x h => K.defined_add_neg_one h, fun Φ h1 => ⟨⟨hF, Or.inl h2⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hF.self_of_nhds)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one p hF0]
  generalize hs : 2 * p + 1 = s at h2 ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReduction_holds_real : rubi01_01_02_01Rule005QuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  show rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.HoldsForAllExponents .real
  exact rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_01Rule005QuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_01Rule005QuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  show rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.HoldsForAllExponents .complex
  exact rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

/-- 1.1.2.1 #2: at `a = 0`, `b = 1` and `x = 1` the integrand is a power of `1`, but the result
divides by `a`. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_real :
    ¬rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, env,
      PowerExtension.real, FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_pos_near_one.mono fun x h => Or.inr (Or.inl h)⟩,
      Section01_01_02.eventually_sq_pos_near_one.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    exact (Real.rpow_pos_of_pos h _).ne'
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG.2

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_complex :
    ¬rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, env,
      PowerExtension.complex, FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    refine ⟨⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_mem_slitPlane_near_one.mono fun x h => Or.inr (Or.inl h)⟩,
      Section01_01_02.eventually_sq_mem_slitPlane_near_one.mono fun x h => Or.inr (Or.inr ⟨?_, -1, by simp⟩)⟩
    rintro rfl
    simp at h
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG.2

/-- 1.1.2.1 #3: the same at `p = -5/2`. -/
theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReduction_not_holds_real :
    ¬rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real]
    rw [Real.rpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.body := by
    simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_pos_near_one.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" (1))
      ((rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      assignmentWithIntegralValues, Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReduction_not_holds_complex :
    ¬rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "p" then -5 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex]
    rw [Complex.cpow_neg_one]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by norm_num, by norm_num⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.body := by
    simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    exact ⟨Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _,
      Section01_01_02.eventually_sq_mem_slitPlane_near_one.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" (1)) i.2) (1) := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" (1))
      ((rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs (1) hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_01Rule003QuadraticBinomialPowerReduction, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      assignmentWithIntegralValues, Function.update] at hG
  exact Section01_01_02.neg_one_not_nonneg_integer hG

end

end OSR.Rubi
