module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To118
public import OSR.Toolkit.General
public import OSR.Toolkit.TrinomialProducts
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.Rubi.Chapter01.Section01_02_01_03.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PerfectSquarePower
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsIn I := by
  exact Toolkit.reduction_holds_of_constant_right_factor C rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions Toolkit.productOfLinearPowersMAndN Toolkit.powerPOfQuadraticABC Toolkit.aPowerP (by decide)
    (by simp [Toolkit.productOfLinearPowersMAndN, Toolkit.powerMOfLinearDE, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.quadratic_power_eq_constant_of_constant_case

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.Holds .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.Holds .complex :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting])).2.2
    simpa [eval] using H
  have E1 : ((env "e"*env "f")+(env "d"*env "g"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))) (by simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "d"*env "f")+(env "e"*env "g"*(z^2)))=(env "d"+(env "e"*z))*(env "f"+(env "g"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real := rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex := rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

end

section

open OSR OSR.Calculus

def rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting with
  id := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real  :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 _root_.OSR.Toolkit.eOverGPowerM := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at rel
  have ratioPos := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := linear_eq_ratio_mul_linear (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.eOverGPowerM) (by decide) (rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real)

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

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 3440
  description := "RUBI 1.2.1.3 #5"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#5"

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℝ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℂ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

end

section

open Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.result
      rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase, Toolkit.productOfLinearPowersMAndN, Toolkit.powerMOfLinearDE, Toolkit.aPowerP, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, DefinedWithPowers, evalWithPowers,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  obtain ⟨hb, -, hc⟩ := hcs
  simp [hc] at hb hF ⊢
  simp [hb] at hF ⊢
  refine ⟨hF.1, fun Φ h1 => ⟨hF.2, ?_⟩⟩
  simpa only [mul_comm (P.pow (env "a") (env "p"))] using
    h1.const_mul (P.pow (env "a") (env "p"))

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_real : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_complex : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .complex :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #4: the quadratic has discriminant `0`, and `p` is an integer. -/
theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h, hp, he, hm, hg, hn, ha, hb, hc, hp0⟩ := hcs
  obtain ⟨k, rfl⟩ := exists_eq_intCast_of_toInt? hp
  obtain ⟨hD, hQ⟩ := hF
  have hL := fun x hx => Toolkit.perfect_square_pow K k h hc x hx
  have hck := zpow_ne_zero k hc
  refine ⟨⟨hD, hQ.mono fun x hx => (hL x hx).1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simpa [K.pow_int] using And.intro (K.int_defined c k hc) (Or.inl hck)
  · rw [(hL t hQ.self_of_nhds).2]
    exact (hΦ.const_mul _).congr_deriv (by ring)

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, hf, hn⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  let D := b * (p + 1) * (e * f + -(d * g))
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn.1.1 hn.1.2) hn.2
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl hn⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_trinomial a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (-(f * g))).mul h2).mul_const D⁻¹ using 1
  · funext v
    simp only [Pi.mul_apply]
    ring
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  rw [hm']
  have hc : c ≠ 0 := by
    intro h
    have hb2 : b ^ 2 = 0 := by simpa [h] using hq
    exact (pow_ne_zero 2 hn.1.1) hb2
  have hbf : b * f - 2 * a * g = 0 := by
    apply (mul_eq_zero.mp (show 2 * c * (b * f - 2 * a * g) = 0 by
      linear_combination g * hq + b * hf)).resolve_left (mul_ne_zero two_ne_zero hc)
  linear_combination X * Y * (p + 1) *
    (-(e * f) * hbf + -(d * g * t) * hf)

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.body
      rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel, hd, hf⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : 𝕜) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) m) :
      P.powDefined (d * f + e * g * z ^ 2) m ∧
      P.pow (d * f + e * g * z ^ 2) m = P.pow (d + e * z) m * P.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? m = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact combine d e f g m z (hd.resolve_left hi') (hf.resolve_left hi') hrel hi h₁ h₂
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_02.complex_pow_mul_of_opposite_slopes

theorem Section01_02_01_03.complex_pow_add (u m n : ℂ) (hm : PowerExtension.complex.powDefined u m)
    (hn : PowerExtension.complex.powDefined u n) : PowerExtension.complex.powDefined u (m + n) ∧
    PowerExtension.complex.pow u (m + n) = PowerExtension.complex.pow u m * PowerExtension.complex.pow u n := by
  refine ⟨?_, Complex.cpow_add _ _ (PowerDerivativeLaws.complex.ne_zero _ _ hm)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, j + k, by push_cast; rfl⟩

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ r u m : 𝕜, I.lt 0 r → P.powDefined (r * u) m →
      r ≠ 0 ∧ P.powDefined r m ∧ P.powDefined u m ∧ P.pow (r * u) m = P.pow r m * P.pow u m)
    (combine : ∀ u m n : 𝕜, P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n) ∧ P.pow u (m + n) = P.pow u m * P.pow u n) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body
      rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hg
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  let r := e * g⁻¹
  have factor (z : 𝕜) : d + e * z = r * (f + g * z) := by
    dsimp [r]
    field_simp
    linear_combination -hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) n) :
      P.powDefined r m ∧ P.powDefined (f + g * z) (m + n) ∧
      P.pow (d + e * z) m * P.pow (f + g * z) n = P.pow r m * P.pow (f + g * z) (m + n) := by
    rw [factor] at h₁ ⊢
    obtain ⟨-, hR, hM', hpow⟩ := scale r (f + g * z) m hr h₁
    obtain ⟨hh, hsum⟩ := combine (f + g * z) m n hM' h₂
    exact ⟨hR, hh, by rw [hpow, hsum, mul_assoc]⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  obtain ⟨hR, -, heq⟩ := step t hL.self_of_nhds hM.self_of_nhds
  refine ⟨⟨hg, hR⟩, ?_⟩
  rw [heq, mul_assoc]
  exact h.const_mul (P.pow r m)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  apply rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ Section01_02_01_03.real_pow_add
  intro r u m hr hm
  change 0 < r at hr
  refine ⟨hr.ne', Or.inl hr, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have hu := pos_of_mul_pos_right h hr.le
    exact ⟨Or.inl hu, Real.mul_rpow hr.le hu.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h, j, rfl⟩,
      by simp [PowerExtension.real, Real.rpow_intCast, mul_zpow]⟩

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := by
  apply rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ Section01_02_01_03.complex_pow_add
  intro r u m hr hm
  change (0 : ℂ).im = 0 ∧ r.im = 0 ∧ (0 : ℂ).re < r.re at hr
  obtain ⟨-, hi, hp⟩ := hr
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hm
  have hu := right_ne_zero_of_mul h0
  refine ⟨left_ne_zero_of_mul h0, Or.inl hs, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have harg : (r * u).arg = u.arg := by rw [hr', Complex.arg_real_mul _ hp]
    have hu' : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨harg ▸ Complex.slitPlane_arg_ne_pi h, hu⟩
    refine ⟨Or.inl hu', Complex.mul_cpow ?_ _⟩
    rw [show r.arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨hp.le, hi⟩, zero_add]
    exact u.arg_mem_Ioc
  · exact ⟨Or.inr ⟨hu, j, rfl⟩, by simp [PowerExtension.complex, Complex.cpow_intCast, mul_zpow]⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex :
    Toolkit.WeightedRecurrenceStep FieldInterpretation.complex rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 _root_.OSR.Toolkit.eOverGPowerM := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, FieldInterpretation.complex, Condition.Holds] at rel
  have ratioPos := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, im, FieldInterpretation.complex, Condition.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm, hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm, hn, hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,Toolkit.assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.complex,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := by
    intro h
    simp [h] at ratioPos
  have fac := Toolkit.linear_eq_ratio_mul_linear (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := Toolkit.zpow_add_with_base_ne_zero (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex :=
  Toolkit.scaled_rewriting_holds_of_weighted_recurrence (C := _root_.OSR.Toolkit.eOverGPowerM) (by decide) rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section
open Calculus

/-- RUBI 1.2.1.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormSourceCopy : CalculusRule := { rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
  id := "integration.rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormSourceCopy"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
  priority := 101288
  description := "RUBI 1.2.1.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
    "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#5" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions ++
    [.ne (.var "e") (.int 0), .ne (.var "m") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

end

end OSR.Rubi
