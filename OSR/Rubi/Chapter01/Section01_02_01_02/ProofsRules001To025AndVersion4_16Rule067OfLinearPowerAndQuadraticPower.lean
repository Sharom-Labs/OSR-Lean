module

public import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.QuadraticRuleCopies
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PerfectSquarePower
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus

def rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting with
  id := rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting

/-- Release 1.2.1.2 #1 with its nondegeneracy condition: at `a = d = 1`, all other constants `0`,
the integrand is `1`, but the integral contains `(b / 2 + c x)^(2 p)`, a power of `0`. -/
theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_not_holds_real : ¬rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.body := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env] at hI

/-- The same constants over `ℂ`. -/
theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_not_holds_complex : ¬rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.body := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h env hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env] at hI

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_not_holds_with_principal_values : ¬rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "d" then 1 else if s = "a" then 1 else 0
  have hcs : ∀ c ∈ rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    exact ⟨⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.body := by
    simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]
    filter_upwards with v using Or.inl ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩
  have hI := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env]) hcs (1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate, env] at hI

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.HoldsIn I := by
  exact Toolkit.reduction_holds_of_constant_right_factor C rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions Toolkit.powerMOfLinearDE Toolkit.powerPOfQuadraticABC Toolkit.aPowerP (by decide)
    (by simp [Toolkit.powerMOfLinearDE, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.quadratic_power_eq_constant_of_constant_case

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_real_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.Holds .real :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_complex_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.Holds .complex :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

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

def Section01_02_01_02.conditionCIsNonzero : Condition := .ne (.var "c") (.int 0)

def Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero : Condition := .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)

def rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate : CalculusRule := {rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy with
  id := "integration.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate"
  conditions := rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.conditions ++ [Section01_02_01_02.conditionCIsNonzero, Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero]}

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem Section01_02_01_02.quadratic_monomial_power_normal_form (c e s : K) (j h : ℤ) (hc : c ≠ 0) :
    e^(2*h-1) * (c*s^2)^(j+h) * (c^h * (2*(j+h):ℤ))⁻¹ =
    (e^(2*h-1)*c^j*(↑(2*(j+h):ℤ):K)⁻¹) * s^(2*(j+h)) := by
  rw [mul_zpow, zpow_add₀ hc]
  rw [show (s^2)^(j+h)=s^(2*(j+h)) by rw [zpow_mul]; norm_num]
  field_simp [zpow_ne_zero h hc]

theorem Section01_02_01_02.hasDerivAt_quadratic_monomial_power (c e s : K) (j h : ℤ) (hc : c≠0)
    (hn : (2*(j+h):ℤ)≠0) (hs : s≠0 ∨ (0≤2*h-1 ∧ 0≤j)) :
    HasDerivAt (fun z : K => e^(2*h-1)*(c*z^2)^(j+h)*(c^h*(2*(j+h):ℤ))⁻¹)
      ((e*s)^(2*h-1)*(c*s^2)^j) s := by
  let N := 2*(j+h)
  have dn : (↑N:K)≠0 := by exact_mod_cast hn
  have within : s≠0 ∨ 0≤N := hs.imp_right (fun hs => by dsimp [N]; omega)
  have step := (hasDerivAt_zpow N s within).const_mul (e^(2*h-1)*c^j*(↑N:K)⁻¹)
  simp_rw [quadratic_monomial_power_normal_form c e _ j h hc]
  apply step.congr_deriv
  have split : s^(N-1)=s^(2*h-1)*s^(2*j) := by
    have ex : N-1=(2*h-1)+2*j := by dsimp [N]; ring
    rw [ex]
    rcases hs with nz|⟨hm,hj⟩
    · exact zpow_add₀ nz _ _
    · lift (2*h-1) to ℕ using hm with m em
      have h₂ : 0 ≤ 2*j := by omega
      lift (2*j) to ℕ using h₂ with n en
      simp only [← Int.natCast_add,zpow_natCast,pow_add]
  rw [split, mul_zpow, mul_zpow, show (s^2)^j=s^(2*j) by rw [zpow_mul]; norm_num]
  field_simp [dn]

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have disc := gs rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  have affine := gs rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  have odd := gs rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  have cn := gs rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  have res := gs rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions[4] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate,rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy,Section01_02_01_02.conditionCIsNonzero,Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero,Condition.Holds,Defined,eval,two,neg] at disc affine odd cn res
  obtain ⟨k,hk⟩ := odd
  let h : ℤ := k+1
  have hm : env "m" = (↑(2*h-1):K) := by
    have eq := (I.toInt?_eq _ _).1 hk
    dsimp [h]
    push_cast
    linear_combination 2*eq
  obtain ⟨j,hj⟩ : ∃ j,I.toInt? (env "p")=some j := by
    cases hk : I.toInt? (env "p") with
    | none =>
      have atT := source.self_of_nhds
      simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate,rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy,Defined,eval,two,hk] at atT
    | some j => exact ⟨j,rfl⟩
  have hp := (I.toInt?_eq _ _).1 hj
  have im : I.toInt? (env "m") = some (2*h-1) := (I.toInt?_eq ..).2 hm
  have half : (env "m"+1)*(2:K)⁻¹=(h:K) := by rw [hm]; push_cast; ring
  have ih : I.toInt? ((env "m"+1)*(2:K)⁻¹)=some h := (I.toInt?_eq ..).2 half
  have ihj : I.toInt? (env "p"+(env "m"+1)*(2:K)⁻¹)=some (j+h) := (I.toInt?_eq ..).2 (by rw [half,hp];push_cast;ring)
  have nr : env "m"+2*env "p"+1=(↑(2*(j+h):ℤ):K) := by rw [hm,hp];push_cast;ring
  have nr0 : (2*(j+h):ℤ)≠0 := by intro z; rw [nr,z] at res;simp at res
  let w := env "b" / (2*env "c")
  have quad (v : K) : env "a"+env "b"*v+env "c"*v^2 = env "c"*(v+w)^2 := by
    dsimp [w]; field_simp [cn];linear_combination -disc
  have lin (v : K) : env "d"+env "e"*v = env "e"*(v+w) := by
    dsimp [w]; field_simp [cn];linear_combination affine
  constructor
  · filter_upwards [source] with v src
    simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate,rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at src ⊢
    refine ⟨⟨fun hm => (src.1 hm).1, fun q => ?_⟩, zpow_ne_zero h cn, ?_⟩
    · by_cases jneg : j<0
      · exact src.2 jneg
      · exact (src.1 (by omega)).2
    · exact_mod_cast (show j+h≠0 by omega)
  · have st := source.self_of_nhds
    simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate,rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy,Defined,eval,two,neg,im,hj,ih,ihj,cn,nr,quad,lin] at st ⊢
    have hs : t+w≠0 ∨ (0≤2*h-1 ∧ 0≤j) := by
      by_cases hw : t+w=0
      · right
        exact ⟨by by_contra! hh;exact (st.1 (by omega)).2 hw, by by_contra! jj;exact st.2 jj hw⟩
      · exact Or.inl hw
    have H := (Section01_02_01_02.hasDerivAt_quadratic_monomial_power (env "c") (env "e") (t+w) j h cn nr0 hs).comp t ((hasDerivAt_id' t).add_const w)
    simpa [Function.comp_def] using H

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.Holds .real := rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.Holds .complex := rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #19 fails over `ℝ` at `a = 0`, `e = 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting_not_holds_real : ¬rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting h (by simp [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting] at hΦ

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

open OSR OSR.Calculus

/-- `r1212c22` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate : CalculusRule :=
  { rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution with
    id := rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.2 #22: rewriting as another integral. -/
theorem rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions
      rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.body
        rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.result
      rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.integrals
        rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x m :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + (-(b ^ 2 * (4 * c)⁻¹)) + c * x ^ 2 *
    (e ^ 2)⁻¹) p :=
    (((((hasDerivAt_id' (d + e * t)).fun_pow 2).const_mul _).mul_const _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹) p
      have hw := hbb.self_of_nhds
      rw [show a + b * t + c * t ^ 2 = a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹
        by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : a + (-(b ^ 2 * (4 * c)⁻¹)) + c * (d + e * t) ^ 2 * (e ^ 2)⁻¹ = a + b * t + c * t ^ 2 := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  field_simp

theorem rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real : rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex : rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #1 with `c = 0`: the quadratic is the constant `a`. -/
theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.body rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.result
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase, Toolkit.powerMOfLinearDE, Toolkit.aPowerP,
    Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨h0, -, rfl⟩ := hcs
  obtain rfl : b = 0 := by simpa using h0
  simp only [zero_mul, add_zero] at hF ⊢
  refine ⟨hF.1, fun Φ hΦ => ⟨hF.2.self_of_nhds, ?_⟩⟩
  simpa only [mul_comm] using hΦ.const_mul (P.pow a p)

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_real : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_complex : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #1: the quadratic has discriminant `0`, and `p` is an integer. -/
theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  obtain ⟨h, hp, he, hm, ha, hb, hc, hp0⟩ := hcs
  obtain ⟨k, rfl⟩ := exists_eq_intCast_of_toInt? hp
  obtain ⟨hD, hQ⟩ := hF
  have hL := fun x hx => Toolkit.perfect_square_pow K k h hc x hx
  have hck := zpow_ne_zero k hc
  refine ⟨⟨hD, hQ.mono fun x hx => (hL x hx).1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simpa [K.pow_int] using And.intro (K.int_defined c k hc) (Or.inl hck)
  · rw [(hL t hQ.self_of_nhds).2]
    exact (hΦ.const_mul _).congr_deriv (by ring)

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #2 at `c ≠ 0`: a repeated quadratic and the linear factor with the same root. -/
theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate, Section01_02_01_02.conditionCIsNonzero,
    Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero, rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, hc, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  have hk : (((2 * n + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp
    ring
  rw [hk]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQ0 := hQ.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c ((n + 1 : ℤ) : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨⟨⟨K.int_defined _ _ he, hQ.mono fun x hx => K.defined_add_int _ hx⟩,
    K.int_defined _ _ hc, Or.inl ⟨hcn, hr⟩⟩, ?_⟩
  have h := ((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_int (n + 1) hQ0) (hasDerivAt_trinomial a b c t)).const_mul
      (P.pow e ((2 * n + 1 : ℤ) : 𝕜))).mul_const
    (P.pow c ((n + 1 : ℤ) : 𝕜) * (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1))⁻¹
  convert h using 1
  obtain ⟨y, hy⟩ : ∃ y, y = b / (2 * c) + t := ⟨_, rfl⟩
  have hDy : d + e * t = e * y := by
    rw [hy]
    field_simp
    linear_combination h1
  have hQy : a + b * t + c * t ^ 2 = c * y ^ 2 := by
    rw [hy]
    field_simp
    linear_combination -h0
  have hqy : b + 2 * c * t = 2 * c * y := by
    rw [hy]
    field_simp
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hDy ▸ hD0)
  have hys : (y ^ 2) ^ (n + 1) = y ^ (2 * n + 1) * y := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add_one₀ hy0]
    congr 1
    push_cast
    ring
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  rw [hDy, hqy, hQy, mul_zpow, mul_zpow, hys]
  have hp : p + ((n + 1 : ℤ) : 𝕜) = (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1) / 2 := by
    push_cast
    ring
  rw [hp]
  generalize ((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1 = R at hr ⊢
  generalize P.pow (c * y ^ 2) p = W
  generalize c ^ (n + 1) = C at hcn ⊢
  generalize e ^ (2 * n + 1) = E
  generalize y ^ (2 * n + 1) = Y
  field_simp

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Lowering the exponent of the quadratic, keeping the linear factor. -/
theorem rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.body
      rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb, he, h1⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * p * (b ^ 2 + -(4 * a * c)) * (b * e * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero he h1)
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := b * e * (m + 2 * p + 1))
    (mul_ne_zero (mul_ne_zero (hb) (he)) (h1))
  generalize (b * e * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hb' := mul_inv_cancel₀ hb
  clear * - hk0 hk1 hDi hQi h0 hb he h1 hb'
  have hh : p * (2 * c * d + -(b * e)) = 0 := mul_eq_zero.2 h0
  have hkk : k0 = b * k1 := mul_left_cancel₀ (mul_ne_zero he h1) (by linear_combination hk0 - hk1)
  linear_combination -(U * W * (d + e * t) * ((m + 1) * e * Di + p * (b + 2 * c * t) * Qi)) * hkk -
    k1 * U * W * b * e * (m + 1) * hDi - 4 * c * d * p * k1 * U * W * hQi +
    (k1 * U * W * Qi * t * (b + 2 * c * t) - 2 * k1 * U * W) * hh - U * W * hk1

theorem rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule013LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raising the exponent of the quadratic, keeping the linear factor. -/
theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.body
      rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hc, hp, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have hd0 : d = 0 := by
      have h1 : (2 * c) * d = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero hc)
    exact hDn (by rw [hd0]; ring)
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * c * e * (m + 2 * p + 3) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate) rfl [(.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution, rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h1 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate) rfl [(.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution, rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution])
      have h1 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution_holds_complex : rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate]) (by simp)
    rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution_holds_real : rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate]) (by simp)
    rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution]) (by simp)
    rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution_holds_real : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate, rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitution]) (by simp)
    rubi01_02_01_02Rule022LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution, rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq, ha, hd, hc1, hd0, he, -, -, hc0, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have e1 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  rw [e1] at h2 ⊢
  have h4 : (P.powDefined ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p ↔
        P.powDefined (d + e * x) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p) ∧
      (P.powDefined ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p →
        P.pow ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p =
          P.pow (d + e * x) p * P.pow (a * d⁻¹ + c * e⁻¹ * x) p) := by
    by_cases hp : ∃ n : ℤ, p = n
    · obtain ⟨n, rfl⟩ := hp
      have h5 := L.pow.ne_zero _ _ h2
      obtain ⟨h6, h7⟩ := mul_ne_zero_iff.1 h5
      have p1 := L.pow_eq_of_zpow_eq (e := (n : 𝕜)) n h5 rfl rfl
      have p2 := L.pow_eq_of_zpow_eq (e := (n : 𝕜)) n h6 rfl rfl
      have p3 := L.pow_eq_of_zpow_eq (e := (n : 𝕜)) n h7 rfl rfl
      exact ⟨⟨fun _ => ⟨p2.1, p3.1⟩, fun _ => p1.1⟩, fun _ => by rw [p1.2, p2.2, p3.2, mul_zpow]⟩
    · replace ha := ha.resolve_left hp
      replace hd := hd.resolve_left hp
      replace hc1 := hc1.resolve_left hp
      have hl : I.lt 0 (-c * (e * e)⁻¹) :=
        L.lt_mul _ _ (L.lt_neg _ hc1) (L.lt_inv _ (L.mul_self_pos e he))
      have ha0 := (L.root_of_pos _ ha).2
      have hS : I.lt 0 (a * d⁻¹ * (1 + -c * (e * e)⁻¹ * (d * (d * a⁻¹)))) :=
        L.lt_mul _ _ (L.lt_mul _ _ ha (L.lt_inv _ hd)) (L.one_add_pos _
          (L.lt_mul _ _ hl (L.lt_mul _ _ hd (L.lt_mul _ _ hd (L.lt_inv _ ha)))))
      have h2p : I.lt 0 (2 : 𝕜)⁻¹ := L.lt_inv _ (L.lt_ofNat 2)
      have hl0 := (L.root_of_pos _ hl).2
      refine L.conj _ _ _ _ p (.inr ⟨L.lt_mul _ _ (L.lt_mul _ _ hS h2p) (L.lt_inv _ hl),
        L.lt_mul _ _ hS h2p⟩) ?_
      field_simp
      ring
  have h5 := h4.1.1 h2
  have p1 := L.alg.add (d + e * x) m p h1 h5.1
  refine ⟨⟨p1.1, ⟨hd0, he⟩, h5.2⟩, ?_⟩
  rw [h4.2 h2, p1.2]
  ring

theorem rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_of_laws LogarithmLaws.real

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Lowering the exponent of the quadratic. -/
theorem rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp only [rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hcs
  simp [rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, -mul_eq_zero] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  have hk := mul_ne_zero he hm1
  have hk' := mul_ne_zero (mul_ne_zero hd he) hm1
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 1))⁻¹)).add
    (hΦ.const_mul (-(b * p * (d * e * (m + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 1)) (mul_ne_zero (he) (hm1))
  generalize (e * (m + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := d * e * (m + 1)) (mul_ne_zero (mul_ne_zero (hd) (he)) (hm1))
  generalize (d * e * (m + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = d * k1 := by linear_combination (d * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalize the quadratic where the scaling is defined and the new root is off its cut. -/
def rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting.conditions ++ [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))]
  description := "Scaled quadratic square-root rewriting away from the new branch cut" }

def rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 2`, `c = d = e = 1`, `m = 1/2`, at `x = 1`. -/
theorem rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting, List.mem_singleton, forall_eq,
    List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  try simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  generalize b ^ 2 + -1 * 4 * a * c = D at *
  have hD : D ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x + c * x ^ 2
  let U : ℂ → ℂ := fun x => -1 * c * W x * D⁻¹
  have fac : ∀ x, U x = (-1 * c * D⁻¹) * W x := fun x => by dsimp [U]; ring
  have hk : -1 * c * D⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc0) (inv_ne_zero hD)
  have hw : HasDerivAt W (b + c * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul c)
  have slope : HasNonzeroDerivativeNear t U :=
    ((hasNonzeroDerivativeNear_of_quadratic hc0 (f := W) (fun _ => rfl)).const_mul hk).congr fac
  refine ⟨⟨.of_forall (fun _ => by first | exact hD | exact ⟨hD, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  have eU : -1 * a * c * D⁻¹ + -1 * b * c * t * D⁻¹ + -1 * c ^ 2 * t ^ 2 * D⁻¹ = U t := by
    dsimp [U, W]
    ring
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero hk hw hW w0 hU fac, ?_⟩
  all_goals try rw [eU]
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

end OSR.Rubi
