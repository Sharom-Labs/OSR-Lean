module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
public import OSR.Toolkit.BinomialConditions
public import OSR.Toolkit.QuadraticBinomialReductionCopies
public import OSR.Toolkit.QuadraticBinomialRuleCopies
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.IntegerExponentFromDomain
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section01_01_02_01.rule005_applies_at_one_with_nonzero_integrand : Toolkit.RealRuleAppliesAtOneWithNonzeroIntegrand rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  refine ⟨Toolkit.sampleWithBOneAndGivenAP 0 2,?_,?_,?_⟩
  · projectNum [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,intValue?_eq_some_iff]
    exact Or.inl ⟨8,by norm_num⟩
  · filter_upwards with v
    projectNum [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,two]
  · projectNum [rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy,eval,FieldInterpretation.real,Toolkit.sampleWithBOneAndGivenAP,two]

end

section
open OSR OSR.Calculus

def rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy with
  id := "integration.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate"
  conditions := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy.conditions ++ [.ne (.var "a") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology

theorem Section01_01_02_01.hasDerivAt_quadratic_power_raising_reduction (a b t : ℝ) (j : ℤ) (neg : j < -1) (ha : a≠0) (nz : a+b*t^2≠0)
    (F : ℝ → ℝ) (sl : HasDerivAt F ((a+b*t^2)^(j+1)) t) :
    HasDerivAt (fun z => (-1*z)*(a+b*z^2)^(j+1)*(2*a*((j:ℝ)+1))⁻¹ +
      ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹)*F z) ((a+b*t^2)^j) t := by
  let Q := a+b*t^2
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have powD := (hasDerivAt_zpow (j+1) Q (Or.inl nz)).comp t quad
  have der := ((((hasDerivAt_id' t).const_mul (-1)).mul powD).mul_const (2*a*((j:ℝ)+1))⁻¹).add
    (sl.const_mul ((2*(j:ℝ)+3)*(2*a*((j:ℝ)+1))⁻¹))
  apply der.congr_deriv
  simp only [mul_one, Int.add_sub_cancel, Int.cast_add,Int.cast_one, Nat.reduceSub,pow_one]
  have nj : (j:ℝ)< -1 := by exact_mod_cast neg
  have den : (j:ℝ)+1 ≠0 := by linarith
  change ((-1)*Q^(j+1)+(-1*t)*(((j:ℝ)+1)*Q^j*(b*(2*t))))*_ + _*Q^(j+1)=Q^j
  rw [zpow_add_one₀ nz]
  field_simp [ha,den]
  dsimp [Q]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  obtain ⟨j,hj⟩ := Section01_01_02_01.exists_int_p_of_integrand_eventually_defined env t source
  have pj := (intValue?_eq_some_iff _ _).1 hj
  have g := gs rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Condition.Holds,Defined,eval,FieldInterpretation.real] at g
  have sign : j < -1 := by rw [pj] at g;exact_mod_cast g
  have step : intValue? (env "p" + 1)=some (j+1) := (intValue?_eq_some_iff _ _).2 (by rw [pj];push_cast;ring)
  have ag := gs rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  have ha : env "a"≠0 := by simpa [eval] using ag.2.2
  have den : env "p"+1≠0 := by linarith
  have j0 : j<0 := by omega
  constructor
  · intro i hi
    have eq : i = ("I1", rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,j0] at hv ⊢
    all_goals grind
  · intro Φ slopes
    have sl := slopes rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,den,j0,ha] at hv ⊢
      all_goals grind
    · have st := source.self_of_nhds
      project [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate,rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hj,step,j0] at st ⊢
      have der := Section01_01_02_01.hasDerivAt_quadratic_power_raising_reduction (env "a") (env "b") t j sign ha st (Φ "I1") sl
      simpa [pj] using der

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.1 #9: raising the exponent of `a + b x^2`. -/
theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.body
      rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -, ha⟩ := hcs
  have h2 := (signs p).2 hp
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hFi, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨ha, h2⟩⟩, ?_⟩⟩
  refine ((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds)).mul_const _).neg.add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  field_simp
  ring

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor that is constant over ℝ -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_01Rule009QuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy]) (by simp)
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction_holds_real : rubi01_01_02_01Rule009QuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy]) (by simp)
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_01_02_01Rule009QuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy]) (by simp)
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### `(a + b x²)^(-7/6)` -/

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is `3^(-7/6)`, but the residual
integrand needs the cube root of `1 - 4/3 < 0`, which is not defined over ℝ. -/
theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution_not_holds_real : ¬ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.HoldsForAllExponents .real := by
  intro h
  change SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation HeadInterpretation.none) (PowerExtension.realWithHeads HeadInterpretation.none) "x"
    rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs at h
  let env : String → ℝ := fun s => if s = "a" then -1 else 1
  have ea : env "a" = -1 := rfl
  have eb : env "b" = 1 := rfl
  have hcs : ∀ c ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.realWithHeads HeadInterpretation.none) env c := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.realWithHeads HeadInterpretation.none) (Function.update env "x" v) rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body := by
    have : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + 1 * v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => -1 + 1 * v ^ 2) 2 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    refine this.mono fun v hv => ?_
    slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
    simp only [Section01_01_02_01.real_power_defined_two, Section01_01_02_01.real_power_defined_neg_one_iff, Section01_01_02_01.real_neg_one_is_int_or_power_defined, Section01_01_02_01.realWithHeads_pow_two, Section01_01_02_01.realWithHeads_pow_neg_one, Section01_01_02_01.real_power_defined_nonint_iff_pos _ Section01_01_02_01.seven_sixths_real_ne_int, ea, eb]
    exact ⟨⟨trivial, trivial, hv⟩, (Real.rpow_pos_of_pos hv _).ne'⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).2.self_of_nhds
  simp only [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, substitutedValueAtWithPowers, List.lookup, beq_self_eq_true] at hG
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hG
  simp only [Section01_01_02_01.real_power_defined_two, Section01_01_02_01.real_power_defined_neg_one_iff, Section01_01_02_01.real_neg_one_is_int_or_power_defined, Section01_01_02_01.realWithHeads_pow_two, Section01_01_02_01.realWithHeads_pow_neg_one, Section01_01_02_01.real_power_defined_nonint_iff_pos _ Section01_01_02_01.one_third_real_ne_int, ea, eb,
    Section01_01_02_01.realWithHeads_root_two_eq_sqrt] at hG
  have h1 := hG.1.2.2
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)] at h1
  norm_num at h1

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is `3^(-7/6)`, but the residual
integrand needs the cube root of `1 - 4/3 < 0`, which is on the branch cut over ℂ. -/
theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution_not_holds_complex : ¬ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  change SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none) (PowerExtension.complexWithHeads HeadInterpretation.none) "x"
    rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs at h
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  have ea : env "a" = -1 := rfl
  have eb : env "b" = 1 := rfl
  have hcs : ∀ c ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) env c := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  have hF : ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (Function.update env "x" v) rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body := by
    have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + 1 * v ^ 2) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    refine this.mono fun v hv => ?_
    slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
    simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.complex_seven_sixths_ne_intCast, ea, eb]
    exact ⟨⟨trivial, trivial, hv⟩, (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (Complex.slitPlane_ne_zero hv)⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).2.self_of_nhds
  simp only [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution, substitutedValueAtWithPowers, List.lookup, beq_self_eq_true] at hG
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hG
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_third_complex_ne_int, ea, eb,
    Section01_01_02_01.complexWithHeads_root_two_eq_sqrt] at hG
  have h1 := hG.1.2.2
  rw [mul_pow, inv_pow, show ComplexFunctions.sqrt (-1 + 1 * 2 ^ 2) ^ 2 = -1 + 1 * 2 ^ 2 by simp [ComplexFunctions.sqrt]] at h1
  rw [show (1 : ℂ) + -1 * 1 * (2 ^ 2 * (-1 + 1 * 2 ^ 2)⁻¹) = ((-3⁻¹ : ℝ) : ℂ) by
    push_cast; norm_num, Complex.ofReal_mem_slitPlane] at h1
  norm_num at h1

/-- `rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution` with two changes: `a` has a logarithm, so `a > 0` over ℝ, and over ℂ only points x are
taken where 1 + b x²/a is not a real number ≤ 0 (`offCutComplex`). Without them: at `a = -1`, `b = 1`,
`x = 2` the residual integrand has a power of a negative number. -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate : CalculusRule := { rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution with
  id := rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.id ++ "Nondegenerate"
  conditions := .defined (.app1 .ln (.var "a")) :: rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.conditions
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads], fun E _ => ?_⟩
  have ha' : Condition.ne (.var "a") (.int 0) ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.conditions := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  have hb' : Condition.ne (.var "b") (.int 0) ∈ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.conditions := by
    simp [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  refine ⟨show BranchCutsAreThin _ _ "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body [Section01_01_02_01.onePlusBTimesXSquaredOverA] from
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have a0 := ne_zero_of_conditionHoldsWithPowers hc "a" ha'
    have b0 := ne_zero_of_conditionHoldsWithPowers hc "b" hb'
    refine ⟨.of_forall fun v => ?_, (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv a0 b0).congr fun v => ?_⟩
    · slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA]
      simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff]
      exact ⟨trivial, a0⟩
    · slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA]
      simp only [Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one]
  change SubstitutionHoldsForAllExponents _ _ "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.conditions
    (undefinedOnBranchCutsOf rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body [Section01_01_02_01.onePlusBTimesXSquaredOverA]) rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc =>
    ⟨fun v => 1 * ((env "a" + env "b" * v ^ 2) ^ (2 * 3⁻¹ : ℂ) *
      (env "a" * (env "a" + env "b" * v ^ 2)⁻¹) ^ (2 * 3⁻¹ : ℂ))⁻¹,
    fun v => v * (ComplexFunctions.sqrt (env "a" + env "b" * v ^ 2))⁻¹, fun t hF => ?_⟩
  have a0 := ne_zero_of_conditionHoldsWithPowers hc "a" ha'
  have b0 := ne_zero_of_conditionHoldsWithPowers hc "b" hb'
  have hs : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 2 ∈ Complex.slitPlane ∧
      env "a" * (env "a" + env "b" * v ^ 2)⁻¹ ∈ Complex.slitPlane := hF.mono fun v hv => by
    obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
    slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at h1
    slope_values [Section01_01_02_01.onePlusBTimesXSquaredOverA] at h2
    simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.complex_seven_sixths_ne_intCast] at h1 h2
    refine ⟨h1.1.2.2, ?_⟩
    rw [show env "a" * (env "a" + env "b" * v ^ 2)⁻¹ = (1 + env "b" * v ^ 2 * (env "a")⁻¹)⁻¹ by
      rw [show 1 + env "b" * v ^ 2 * (env "a")⁻¹ = (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ by
        field_simp, mul_inv, inv_inv, mul_comm]]
    exact Section01_01_02_01.inv_mem_slitPlane_of_mem h2
  constructor
  · filter_upwards [Section01_01_02_01.eventually_cpow_mul_div_cpow_eq (q := fun v => env "a" + env "b" * v ^ 2) (2 * 3⁻¹)
      (by fun_prop) hs] with v hv
    rw [hv]
  filter_upwards [hs] with v ⟨hq, hw⟩
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  generalize hqv : env "a" + env "b" * v ^ 2 = q at *
  have q0 := Complex.slitPlane_ne_zero hq
  have w0 := Complex.slitPlane_ne_zero hw
  have S2 : ComplexFunctions.sqrt q ^ 2 = q := by simp [ComplexFunctions.sqrt]
  have S0 : ComplexFunctions.sqrt q ≠ 0 := fun h0 => q0 (by rw [← S2, h0]; norm_num)
  have ey : 1 + -1 * env "b" * (v * (ComplexFunctions.sqrt q)⁻¹) ^ 2 = env "a" * q⁻¹ := by
    rw [mul_pow, inv_pow, S2, ← hqv]; rw [← hqv] at q0; field_simp; ring
  have hd := Section01_01_02_01.hasStrictDerivAt_div_sqrt_quadratic_complex (a := env "a") (b := env "b") (v := v)
    (by rwa [hqv])
  rw [hqv] at hd
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.two_thirds_complex_ne_int,
    Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_third_complex_ne_int, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, hqv, ey]
  obtain ⟨Q, W, Q0, W0, e1, e2, e3, e4, e5, e6⟩ := Section01_01_02_01.powers_eq_powers_of_sixth_and_cube_roots_complex q0 w0
  have p : ∀ z m : ℂ, (PowerExtension.complexWithHeads E).pow z m = z ^ m := fun _ _ => rfl
  simp only [p, e2, e3, e5, e6]
  refine ⟨⟨⟨⟨trivial, .inl hq⟩, S0⟩, trivial⟩, fun E' hE hx => ?_, ⟨⟨trivial, trivial, hw⟩, W0⟩, _, hd,
    mul_ne_zero w0 (inv_ne_zero S0), ?_⟩
  · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hqv, e3, e5]
    simp [hq, q0, hw, Q0, W0]
  · rw [e4, e1]
    field_simp

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads], fun E _ => ?_⟩
  change SubstitutionHoldsForAllExponents _ _ "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.conditions rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.result
    rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.substs
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc =>
    ⟨1 * (env "a" ^ (2 * 3⁻¹ : ℝ))⁻¹, fun v => v * (√(env "a" + env "b" * v ^ 2))⁻¹, fun v hF => ?_⟩
  have a0 : 0 < env "a" := by
    have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and] at h
    exact h
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hF
  simp only [Section01_01_02_01.real_power_defined_two, Section01_01_02_01.real_power_defined_neg_one_iff, Section01_01_02_01.real_neg_one_is_int_or_power_defined, Section01_01_02_01.realWithHeads_pow_two, Section01_01_02_01.realWithHeads_pow_neg_one, Section01_01_02_01.real_power_defined_nonint_iff_pos _ Section01_01_02_01.seven_sixths_real_ne_int] at hF
  have hq := hF.1.2.2
  have hd := Section01_01_02_01.hasStrictDerivAt_div_sqrt_quadratic_real (a := env "a") (b := env "b") (v := v) hq
  generalize hqv : env "a" + env "b" * v ^ 2 = q at *
  have hw : 0 < env "a" * q⁻¹ := mul_pos a0 (inv_pos.2 hq)
  have S0 := (Real.sqrt_pos.2 hq).ne'
  have ey : 1 + -1 * env "b" * (v * (√q)⁻¹) ^ 2 = env "a" * q⁻¹ := by
    have q0 := hq.ne'
    rw [mul_pow, inv_pow, Real.sq_sqrt hq.le, ← hqv]; rw [← hqv] at q0; field_simp; ring
  have ea : env "a" ^ (2 * 3⁻¹ : ℝ) = q ^ (2 * 3⁻¹ : ℝ) * (env "a" * q⁻¹) ^ (2 * 3⁻¹ : ℝ) := by
    rw [← Real.mul_rpow hq.le hw.le]
    congr 1
    field_simp
  slope_values [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution]
  simp only [Section01_01_02_01.real_power_defined_two, Section01_01_02_01.real_power_defined_neg_one_iff, Section01_01_02_01.real_neg_one_is_int_or_power_defined, Section01_01_02_01.realWithHeads_pow_two, Section01_01_02_01.realWithHeads_pow_neg_one, Section01_01_02_01.real_power_defined_nonint_iff_pos _ Section01_01_02_01.two_thirds_real_ne_int,
    Section01_01_02_01.real_power_defined_nonint_iff_pos _ Section01_01_02_01.one_third_real_ne_int, Section01_01_02_01.realWithHeads_rootDefined_two_iff, Section01_01_02_01.realWithHeads_root_two_eq_sqrt, hqv, ey, ea]
  obtain ⟨Q, W, Q0, W0, e1, e2, e3, e4, e5, e6⟩ := Section01_01_02_01.powers_eq_powers_of_sixth_and_cube_roots_real hq hw
  have p : ∀ z m : ℝ, (PowerExtension.realWithHeads E).pow z m = z ^ m := fun _ _ => rfl
  simp only [p, e2, e3, e5, e6]
  refine ⟨⟨⟨⟨trivial, hq.le⟩, S0⟩, trivial⟩, fun E' hE hx => ?_, ⟨⟨trivial, trivial, hw⟩, W0⟩, _, hd,
    mul_ne_zero hw.ne' (inv_ne_zero S0), ?_⟩
  · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hqv, e3, e5]
    simp [hq, hq.ne', hw, Q0, W0]
  · rw [e4, e1]
    field_simp

end OSR.Rubi
