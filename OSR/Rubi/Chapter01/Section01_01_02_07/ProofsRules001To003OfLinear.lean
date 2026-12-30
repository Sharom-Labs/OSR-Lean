module

public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsQuadraticCoefficientCoverage
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.ProportionalFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Any valid admissible environment with a usable input must make the
explicit reciprocal on the right defined. -/
theorem Section01_01_02_07.denominator_ne_zero_of_rule010_holds (I : FieldInterpretation K) (extra : List Condition)
    (holds : AntiderivativeHoldsUnderConditions I "x" (rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions ++ extra) rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.result)
    (env : String → K) (h : ∀ g ∈ rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions ++ extra, g.Holds I env)
    (t : K) (source : ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.body) :
    env "b" * env "c" * env "n" ≠ 0 := by
  have H := (holds env h t source).1.self_of_nhds
  have neg : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,Defined,eval,neg] at H
  simpa only [ne_eq,mul_eq_zero,not_or] using H.2

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.conditions rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.body rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.result rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))≠0 := by
    have h := guards (rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues,guard]
    · have h := ((h1.const_mul (env "c")).add (h2.const_mul (env "d")))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        field_simp [*]

theorem rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.Holds .real := rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_07Rule002LinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus

def rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate : CalculusRule := {rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting with
  id := rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0))] ++ [.ne (.var "c") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.conditions rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.body rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.result rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel : env "b"*(env "c")^2+env "a"*(env "d")^2=0 := by
    have tmp := guards (rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Condition.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have nz : env "c"≠0 := by
    have tmp := guards (rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Condition.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have intact (z : K) (h : env "a"+env "b"*z^2≠0) : env "a"≠0 ∧ env "c"-env "d"*z≠0 := by
    have H := mul_ne_zero (pow_ne_zero 2 nz) h
    rw [←Toolkit.mul_linear_conjugates_eq_quadratic_binomial (x:=z) rel] at H
    exact ⟨left_ne_zero_of_mul H, right_ne_zero_of_mul (right_ne_zero_of_mul H)⟩
  have st := source.self_of_nhds
  esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4] at st
  have ha := (intact t st).1
  constructor
  · intro j mem
    esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,List.mem_cons] at mem
    rcases mem with rfl
    filter_upwards [source] with z h
    esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4] at h ⊢
    simpa [sub_eq_add_neg] using (intact z h).2
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4] at h1
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4,assignmentWithIntegralValues,ha]
    · have h := h1.const_mul ((((env "c")^2)*((env "a")⁻¹)))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,im,i2,i3,i4]
        have hc := (intact t hs).2
        have fact := Toolkit.mul_linear_conjugates_eq_quadratic_binomial (x:=t) rel
        rw [sub_eq_add_neg] at hc fact
        generalize eqQ : env "a"+env "b"*t^2=Q at hs fact ⊢
        generalize eqC : env "c"+ -(env "d"*t)=C at hc fact ⊢
        field_simp [ha,hc,hs]
        linear_combination fact

theorem rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.Holds .real := rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_complex_integer_exponents : rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate.Holds .complex := rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `-1` is not a nonnegative integer. -/
theorem Section01_01_02_07.neg_one_not_nonneg_integer : ¬∃ n : ℤ, intValue? (-1 : 𝕜) = some n ∧ 0 ≤ n := by
  rintro ⟨n, h, hn⟩
  have h1 : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 h).symm
  omega

/-- 1.1.2.7 #3: at `b = 0`, the other constants `1` and `x = 1` the integrand is `2`, but the result
divides by `b`. -/
theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_real :
    ¬rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, env,
      PowerExtension.real, FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    exact Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update] at hG
  exact Section01_01_02_07.neg_one_not_nonneg_integer hG.2

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_complex :
    ¬rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, env,
      PowerExtension.complex, FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    exact Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _
  have hG := (h env hcs (1) hF).1.self_of_nhds
  simp [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update] at hG
  exact Section01_01_02_07.neg_one_not_nonneg_integer hG.2

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_holds_complex_integer_exponents : rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting, rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate]) (by simp)
    rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_holds_real_integer_exponents : rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting, rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate]) (by simp)
    rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_holds_real_integer_exponents
