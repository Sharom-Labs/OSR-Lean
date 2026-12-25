module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To109AndUnreleasedRules090To091AndVersion4_16Rules007To066
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.General
import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_succ_isInteger I env (guards (.int Toolkit.halfOfMPlusOne) (by simp [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Toolkit.halfOfMPlusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #19: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #20: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.2.4 #23: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.result
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hn2, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.2.4 #24: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.conditions
      rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.body rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.result
      rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hl1, hn1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 3 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Release #7: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body
      rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #8: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body
      rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #9: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body
      rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' := (I.toInt?_eq _ _).1 hk
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) k
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #10: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body
      rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' : (m + -1) * 2⁻¹ = ((k - 1 : ℤ) : 𝕜) := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    push_cast
    linear_combination (I.toInt?_eq _ _).1 hk - mul_inv_cancel₀ h2
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) (k - 1)
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * (k - 1) + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H9)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
          (inv_ne_zero (H3)))) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Hg2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a
      * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H4 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H4)
      (by push_cast; ring) (hz5)
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H4))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp6.1, (L.pow.ne_zero _ _ H10), ⟨⟨hp7.1, hp1.1⟩, hp3.1⟩, hp4.1, hp5.1⟩, ⟨⟨⟨⟨hp4.1,
      hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp7.1, hn4⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H4)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a * e ^ 2 + c
      * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H3 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H3)
      (by push_cast; ring) (hz5)
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H3))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H3))
  refine ⟨⟨hp6.1, (L.pow.ne_zero _ _ H8), ⟨⟨hp7.1, hp1.1⟩, hp3.1⟩, hp4.1, hp5.1⟩, ⟨⟨⟨⟨hp4.1,
      hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp7.1, hn4⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_02_02_04Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a
      * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H4 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H4)
      (by push_cast; ring) (hz5)
  have hz6 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz6)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  have hz7 : (-1 : 𝕜) ^ (1 - k3) = ((-1 : 𝕜) ^ k3)⁻¹
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k3) (by norm_num) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz8 : d ^ (1 - k3) = (d ^ k3)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k3) H3 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := -1 * (2 * (k3 : 𝕜))
      * 2⁻¹ + 1) (r := ((-1 : 𝕜) ^ k3)⁻¹ * (-1 : 𝕜) * ((d ^ k3)⁻¹
      * d)) (1 - k3) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz7, hz8])
  have hz9 : e ^ (-k3) = (e ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (2 * (k3 : 𝕜)) * 2⁻¹) (r := (e ^ k3)⁻¹) (-k3) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : x ^ (-(2 * k3)) = ((x ^ k3) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp12 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k3 : 𝕜))) (r := ((x ^ k3) ^ 2)⁻¹) (-(2
      * k3)) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H4))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H4))
  have hn5 : 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) = 2 * ((k2 : 𝕜) + 1) * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨⟨hp1.1, hp6.1⟩, (L.pow.ne_zero _ _ H10), ⟨⟨hp10.1, hp8.1⟩, hp3.1⟩, ⟨hp11.1, hp5.1⟩,
      hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp4.1, hp8.1, hn5⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k3 ≠ 0 := (zpow_ne_zero k3 (by norm_num))
  have hx2 : d ^ k3 ≠ 0 := (zpow_ne_zero k3 H3)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H4)
  have hx5 : x ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow.ne_zero _ _ H9))
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx6 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_02_02_04Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a * e ^ 2 + c
      * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H3 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H3)
      (by push_cast; ring) (hz5)
  have hz6 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz6)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz7 : (-1 : 𝕜) ^ (1 - k3) = ((-1 : 𝕜) ^ k3)⁻¹
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k3) (by norm_num) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz8 : d ^ (1 - k3) = (d ^ k3)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k3) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := -1 * (2 * (k3 : 𝕜))
      * 2⁻¹ + 1) (r := ((-1 : 𝕜) ^ k3)⁻¹ * (-1 : 𝕜) * ((d ^ k3)⁻¹
      * d)) (1 - k3) (mul_ne_zero (by norm_num) (H2))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz7, hz8])
  have hz9 : e ^ (-k3) = (e ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) H3 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := e) (e := -1 * (2 * (k3 : 𝕜)) * 2⁻¹) (r := (e ^ k3)⁻¹) (-k3) (H3)
      (by push_cast; ring) (hz9)
  have hz10 : x ^ (-(2 * k3)) = ((x ^ k3) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp12 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k3 : 𝕜))) (r := ((x ^ k3) ^ 2)⁻¹) (-(2
      * k3)) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz10)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H3))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H3))
  have hn5 : 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k1) ^ 2 * ((k2 : 𝕜) + 1) = 2 * ((k2 : 𝕜) + 1) * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (pow_ne_zero _ (zpow_ne_zero k1 H3))
  refine ⟨⟨⟨hp1.1, hp6.1⟩, (L.pow.ne_zero _ _ H8), ⟨⟨hp10.1, hp8.1⟩, hp3.1⟩, ⟨hp11.1, hp5.1⟩,
      hp12.1⟩, ⟨⟨⟨⟨hp4.1, hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp4.1, hp8.1, hn5⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k3 ≠ 0 := (zpow_ne_zero k3 (by norm_num))
  have hx2 : d ^ k3 ≠ 0 := (zpow_ne_zero k3 H2)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H3)
  have hx5 : x ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow.ne_zero _ _ H7))
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx6 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_02_02_04Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H7)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H9⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H5) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H2)))
          (inv_ne_zero (H2)))) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, H2, H3, ⟨k1, hi1⟩, -, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2)
      * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1
      * 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c
      * x ^ 4)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H11, hp4.1⟩, ⟨⟨⟨hp1.1, H12⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H10) (H4)) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H10) (H2)) (H3)⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + m + 1 = D2 at *
  generalize eD3 : m + 4 * ((k1 : 𝕜) / 2) + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := rubi01_02_02_04Rule027XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
