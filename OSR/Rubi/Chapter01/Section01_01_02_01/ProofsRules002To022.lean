module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.EllipticRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRule
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.WeakerConditions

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

theorem Section01_01_02_01.exists_int_p_of_integrand_eventually_defined (env : String → ℝ) (t : ℝ)
    (src : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.body) :
    ∃ j, intValue? (env "p")=some j := by
  obtain ⟨_,_,j,h,_⟩ := src.self_of_nhds
  exact ⟨j,h⟩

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

/-- RUBI 1.1.2.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 19 (OSR legacy ID). -/
def rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution : CalculusRule := { rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01 with
  id := "integration.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
  priority := 100184
  description := "RUBI 1.1.2.1, source rule 19 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#18" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)] }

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

/-- 1.1.3.1 #25: raising `4⁻¹` by 1. -/
theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.conditions
      rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.result
      rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, Toolkit.not_exists_toInt_five_quarters I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul ((K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_inv hbb0)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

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

theorem rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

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

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution .real :=
  substitutionHoldsForAllExponents_of_sign_factor (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have ha : env "a" < 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨2 * (√(env "b" / -env "a") / env "b"), fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ),
      fun v hF => ?_⟩
    dsimp only [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    simp only [RealRule.rpow_quarter hF₀.1]
    obtain ⟨hU, h⟩ := hF₀
    have ha₀ := ha.ne
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hU
      linarith
    have hb' : 0 < env "b" := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sq_nonneg v)]
    have hs : 0 < env "b" / -env "a" := div_pos hb' (neg_pos.2 ha)
    have e : √(-1 * env "b" * v ^ 2 * (env "a")⁻¹) = √(env "b" / -env "a") * |v| := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp,
        Real.sqrt_mul hs.le,
        Real.sqrt_sq_eq_abs]
    have e₁ : 1 + -1 * (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ = -1 * env "b" * v ^ 2 * (env
      "a")⁻¹ := by
      field_simp
      ring
    have p : 0 ≤ -1 * env "b" * v ^ 2 * (env "a")⁻¹ := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp]
      positivity
    have s := (Real.sqrt_pos.2 hs).ne'
    have hv' := abs_ne_zero.2 hv
    have hy := Real.rpow_pos_of_pos hU 4⁻¹
    have hd := RealRule.hasStrictDerivAt_rpow_quarter (((hasStrictDerivAt_pow 2 v).const_mul (env
      "b")).const_add
      (env "a")) hU
    rw [e₁, e]
    refine ⟨hv, hU, fun E hE hx => ?_, ⟨⟨ha.ne, p⟩, mul_ne_zero s hv'⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e]
      exact ⟨⟨⟨ha.ne, p⟩, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne', hU.ne']
    · have h4 := RealRule.rpow_quarter hU
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
      generalize √(env "b" / -env "a") = S at *
      generalize env "a" + env "b" * v ^ 2 = U at *
      generalize U ^ (4⁻¹ : ℝ) = y at *
      subst h4
      field_simp
      norm_num
      ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_01Rule009QuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy]) (by simp)
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction_holds_real : rubi01_01_02_01Rule009QuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_01Rule009QuadraticBinomialPowerReduction, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy]) (by simp)
    rubi01_01_02_01Rule009QuadraticBinomialPowerReductionNondegenerate_holds_real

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
theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution_not_holds_complex : ¬ rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution.HoldsForAllExponents .complex := by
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
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionNondegenerate .complex := by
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

/-! ### `1/(a + b x²)`: `arctan` -/

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_pos_of_div_pos h.2 hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [ha.le, hb.le, sa.ne', sb.ne'], ?_⟩
  have hl : HasDerivAt (fun v => √b * v * (√a)⁻¹) (√b * (√a)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √b).mul_const (√a)⁻¹
  refine (hl.arctan.const_mul ((√b)⁻¹ * (√a)⁻¹)).congr_deriv ?_
  have : 0 < a + b * t ^ 2 := by positivity
  field_simp
  rw [ea, eb]
  ring

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => 1) (by
    simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos h0 b0 hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_pos_of_div_pos (a := -a) (b := -b)
    (by simpa [inv_neg] using h.2) (by simpa using hab)
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [sa.ne', sb.ne', neg_nonneg.1 ha.le, neg_nonneg.1 hb.le], ?_⟩
  have hl : HasDerivAt (fun v => √(-b) * v * (√(-a))⁻¹) (√(-b) * (√(-a))⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √(-b)).mul_const (√(-a))⁻¹
  refine ((hl.arctan.const_mul ((√(-b))⁻¹ * (√(-a))⁻¹)).neg).congr_deriv ?_
  have : a + b * t ^ 2 < 0 := by nlinarith [sq_nonneg t]
  have := this.ne
  field_simp
  rw [ea, eb]
  field_simp
  ring

/-- counterexample: at `a = b = -1` the result is `-arctan x`, which is not continuous at `x = 2i`,
on its branch cut; the integrand `1/(-1 - x²)` is defined there. -/
theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => -1) (by
    simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt.neg
  · simpa [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, ComplexFunctions.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), -1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := -1 * a) (b := -1 * b)
    (by rwa [show -1 * a * (-1 * b)⁻¹ = a * b⁻¹ by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt (-1 * a) = A, ComplexFunctions.sqrt (-1 * b) = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  refine ⟨by simp [sc.ne', h.le, a0, b0], ?_⟩
  have hl : HasDerivAt (fun v => v * (√(a * b⁻¹))⁻¹) (√(a * b⁻¹))⁻¹ t := by
    simpa using (hasDerivAt_id t).mul_const (√(a * b⁻¹))⁻¹
  refine (hl.arctan.const_mul (√(a * b⁻¹) * a⁻¹)).congr_deriv ?_
  generalize √(a * b⁻¹) = s at *
  have hb : b = a / s ^ 2 := by rw [ec]; field_simp
  have h2 : 0 < s ^ 2 + t ^ 2 := by positivity
  have h3 := h2.ne'
  rw [hb]
  field_simp

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => 1) (by
    simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, ComplexFunctions.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  obtain ⟨mc, nc, ec⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real h0
  generalize ComplexFunctions.sqrt (a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `1/(a + b x²)`: `arctanh` -/

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² < -a`, although the integrand has one. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_neg_of_div_neg h hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 (neg_pos.2 hb)
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt (neg_pos.2 hb).le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (c := (√a * √(-b))⁻¹) (f := fun v => √(-b) * v * (√a)⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √(-b)).mul_const (√a)⁻¹)
    (by field_simp; rw [ea]) hF
  exact ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := a) (b := -1 * b)
    (by rwa [show a * (-1 * b)⁻¹ = -1 * (a * b⁻¹) by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt (-1 * b) = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² > -a`, although the integrand has one. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨hb, ha⟩ := Section01_01_02_01.pos_and_neg_of_div_neg (a := b) (b := a) (by
    rw [← div_eq_mul_inv, div_neg_iff] at h ⊢; tauto) hab.symm
  have sa := Real.sqrt_pos.2 (neg_pos.2 ha)
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt (neg_pos.2 ha).le
  have eb := Real.sq_sqrt hb.le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (c := -(√(-a) * √b)⁻¹) (f := fun v => √b * v * (√(-a))⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √b).mul_const (√(-a))⁻¹)
    (by field_simp; rw [ea]) hF
  refine ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, ?_⟩
  convert h2 using 2
  ring

/-- `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := -1 * a) (b := b)
    (by rwa [mul_assoc]) b0 hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt (-1 * a) = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `x² > -a/b`, although the integrand has one. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have h : 0 < -(a * b⁻¹) := neg_pos.2 h
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (b := b) (c := √(-(a * b⁻¹)) * a⁻¹) (f := fun v => v * (√(-(a * b⁻¹)))⁻¹)
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const (√(-(a * b⁻¹)))⁻¹)
    (by rw [one_mul, mul_right_comm, mul_inv_cancel₀ sc.ne', one_mul]) hF
  exact ⟨by simpa [sc.ne', (neg_pos.1 h).le, a0, b0, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine Section01_01_02_01.holdsForAllExponentsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  rw [← mul_assoc] at h0
  obtain ⟨mc, nc, ec⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real h0
  generalize ComplexFunctions.sqrt (-1 * a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `(a + b x²)^(-1/2)` -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (R : EllipticRadicandLaws I P) (A : InverseFunctionDerivativeLaws I)
    (hD : ∀ w, I.rootDefined (1 + w ^ 2) 2 → 1 + w ^ 2 ≠ 0 → I.fnDefined .arcsinh w) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ hb
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne_zero da a0
  have rb := R.root_ne_zero db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 + (I.root b 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsinh (I.root b 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      exact hD _ m1 fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  have h1 := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root b 2 * v * (I.root a 2)⁻¹) (I.root b 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root b 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsinh _ h1).comp t hl).mul_const (I.root b 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (R : EllipticRadicandLaws I P) (A : InverseFunctionDerivativeLaws I)
    (hD : ∀ w, I.rootDefined (1 - w ^ 2) 2 → 1 - w ^ 2 ≠ 0 → I.fnDefined .arcsin w) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ (R.neg_pos _ hb)
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne_zero da a0
  have rb := R.root_ne_zero db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 ∧
      I.fnDefined .arcsin (I.root (-b) 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      have n : 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 := fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
      exact ⟨n, hD _ m1 n⟩
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  obtain ⟨n1, h1⟩ := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root (-b) 2 * v * (I.root a 2)⁻¹)
      (I.root (-b) 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root (-b) 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsin _ h1 n1).comp t hl).mul_const (I.root (-b) 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

end

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.real HeadInterpretation.none) InverseFunctionDerivativeLaws.real fun _ _ _ => trivial

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.Holds .complex :=
  rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.complex HeadInterpretation.none) InverseFunctionDerivativeLaws.complex fun w h h0 => by
    have h1 : 1 + w ^ 2 ∈ Complex.slitPlane := h.2.resolve_right h0
    rw [add_comm] at h1
    exact h1

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.real HeadInterpretation.none) InverseFunctionDerivativeLaws.real fun w h _ => by
    have h1 : 0 ≤ 1 - w ^ 2 := h.2
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.Holds .complex :=
  rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.complex HeadInterpretation.none) InverseFunctionDerivativeLaws.complex fun _ h h0 => h.2.resolve_right h0

/-- From `rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01`, which holds with fewer conditions. -/
theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01) rfl [] (by simp [rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution, rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01]) (by simp)
    rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_real

/-- From `rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01`, which holds with fewer conditions. -/
theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01) rfl [] (by simp [rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution, rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01]) (by simp)
    rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_complex

/-! ### `(a + b x²)^(-1/4)` for `a < 0` -/

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution .complex := by
  change SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none) (PowerExtension.complexWithHeads HeadInterpretation.none) "x"
    rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.conditions rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.substs
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc => ?_
  have ha : ∃ r : ℝ, 0 < r ∧ env "a" = -r := by
    have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex] at h
    exact ⟨-(env "a").re, by simpa using h.2, Complex.ext (by simp) (by simpa using h.1)⟩
  have b0 : env "b" ≠ 0 := by
    have h := hc _ (List.mem_of_getElem? (i := 1) rfl)
    simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex] using h
  obtain ⟨r, hr, ha⟩ := ha
  refine ⟨fun v => 2 * ComplexFunctions.sqrt (env "b" / r * v ^ 2) * (env "b" * v)⁻¹,
    fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ), fun t hF => ?_⟩
  slope_values [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution] at hF ⊢
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_four, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_four, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff,
    Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_quarter_ne_int] at hF ⊢
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : ∀ v, env "b" / r * v ^ 2 = 1 + (env "a" + env "b" * v ^ 2) / r := fun v => by
    rw [ha]; field_simp; ring
  have hS : ∀ᶠ v in 𝓝 t, env "b" / r * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => by
    rw [e1]; exact Section01_01_02_01.one_add_div_pos_mem_slitPlane hr hv.1.2.2
  constructor
  · obtain ⟨t0, h⟩ := Section01_01_02_01.eventually_sqrt_mul_sq_eq_mul_div hS.self_of_nhds
    filter_upwards [h, eventually_ne_nhds t0] with v hv v0
    rw [hv]
    field_simp
  · filter_upwards [hF, hS] with v hv hs
    have hq := hv.1.2.2
    have q0 := Complex.slitPlane_ne_zero hq
    have v0 : v ≠ 0 := by rintro rfl; simp at hs
    have s0 : ComplexFunctions.sqrt (env "b" / r * v ^ 2) ≠ 0 := fun h0 => by
      have := complex_sqrt_re hs
      simp [h0] at this
    have a0 : env "a" ≠ 0 := by rw [ha]; exact neg_ne_zero.2 r0
    have hY : (PowerExtension.complexWithHeads HeadInterpretation.none).pow (env "a" + env "b" * v ^ 2) (1 * 4⁻¹) =
        (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) := by rw [one_mul]; rfl
    have h4 : ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 = env "a" + env "b" * v ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    have e2 : -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / r * v ^ 2 := by
      rw [ha]; field_simp
    have e3 : 1 + -1 * ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 * (env "a")⁻¹ =
        env "b" / r * v ^ 2 := by
      rw [h4, e1, ha]; field_simp
    have hd : HasStrictDerivAt (fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) _ v :=
      (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add (env "a")).cpow_const hq
    rw [Complex.cpow_sub _ _ q0, Complex.cpow_one] at hd
    have Y0 : (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) ≠ 0 := fun h0 => q0 (by
      rw [← h4, h0]; norm_num)
    rw [e3, hY]
    refine ⟨⟨hv.1, rfl⟩, fun E hE hx => ?_, ⟨trivial, ⟨⟨trivial, a0⟩, .inl hs⟩, s0⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e2]
      exact ⟨⟨⟨⟨trivial, a0⟩, .inl hs⟩, mul_ne_zero b0 v0⟩, rfl⟩
    · simp [b0, v0, Y0, q0]
    · generalize (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) = Y at *
      generalize ComplexFunctions.sqrt (env "b" / r * v ^ 2) = S at *
      rw [← h4]
      push_cast
      field_simp
      norm_num

end OSR.Rubi
