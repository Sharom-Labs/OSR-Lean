module

public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.body rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.result rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    rcases hr : I.toInt? (env "r") with _|jr
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near2 : ∀ᶠ u in 𝓝 (t^2), jr<0 → (env "e"+(env "f"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "e"+(env "f"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1,near2] with u wdom d0 d1 d2
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus

def rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]}

/-- `rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion` with `f / g ^ 2` for the release's `f / e ^ 2`. -/
def rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected : CalculusRule := {rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "Corrected"
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f")
    (.pow (.pow (.var "g") (.int 2)) (.int (-1)))) (.var "I2"))}

/-- `rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion` with `f / g ^ 2` for the release's `f / e ^ 2`. -/
def rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected : CalculusRule := {rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.id ++ "Corrected"
  result := .app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f")
    (.pow (.pow (.var "g") (.int 2)) (.int (-1)))) (.var "I2"))}

def rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate", conditions := [.int (.var "r"), .gt (.var "r") (.int (0))] ++ [.ne (.var "e") (.int 0), .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int (2)))) (.app2 .mul (.var "f") (.pow (.var "g") (.int (2))))]}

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

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp] at hs
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq] at hs
  have vq := (I.toInt?_eq _ _).1 hq
  have sm : I.toInt? (env "m"+(2:K))=some (jm+(2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  constructor
  · intro j mem
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,hm,hp,hq,sm]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_add_two_of_defined (env "g"*t) jm dom]
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination W*P*Q*t^2*scale

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.Holds .complex := rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux   : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have scale : env "f"*env "e"^2=env "f"*env "g"^2 := by
    have tmp := guards (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm] at hs
  have vm := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq] at hs
  have vq := (intValue?_eq_some_iff _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr] at hs
  have vr := (intValue?_eq_some_iff _ _).1 hr
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have sr : intValue? (env "r"+(-1:ℝ))=some (jr+(-1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vr];push_cast;ring)
  have pos : 0 < env "r" := by
    have tmp := guards (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have positive : 0<jr := by exact_mod_cast (show (0:ℝ)<jr by rwa [←vr])
  constructor
  · intro j mem
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul ((env "e"))).add (h2.const_mul (((env "f")*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,hr,sm,sr]
        have dom : jm<0 → (env "g"*t)≠0 := by simpa only [ne_eq,mul_eq_zero,not_or] using (show jm<0 → env "g"≠0 ∧ t≠0 by tauto)
        rw [Toolkit.zpow_add_two_of_defined (env "g"*t) jm dom]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "e"+env "f"*t^2) jr positive]
        generalize (env "e"+env "f"*t^2)^(jr+ -1) = V
        generalize (env "a"+env "b"*t^2)^jp = P
        generalize (env "c"+env "d"*t^2)^jq = Q
        generalize (env "g"*t)^jm = W
        field_simp [nz]
        linear_combination V*W*P*Q*t^2*scale

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.Holds .real := rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ¬ ReductionHolds I "x" (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:K)
  intro valid
  have gs : ∀ c ∈ (rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds I sample := by norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  have hf : ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update sample "x" z) rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body := by
    filter_upwards [] with z 
    norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some] at *
  have slopes : ∀ h ∈ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals, HasDerivAt ((fun (_ : String) (v : K) => 4*v) h.1)
      (eval I (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:K)).const_mul 4 using 1 <;> norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : K) => 4*v) slopes).2
  have got : HasDerivAt (fun v:K => 2*(4*v)+(2^2:K)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some,assignmentWithIntegralValues]
  have actual := (((hasDerivAt_id' (1:K)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:K)).const_mul 4).const_mul ((2^2:K)⁻¹))
  have no := got.unique actual
  norm_num at no

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .real := by
  intro h
  apply rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents FieldInterpretation.real
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .complex := by
  intro h
  apply rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents FieldInterpretation.complex
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux  : ¬ ReductionHolds FieldInterpretation.real "x" (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.conditions ++ [.ne (.var "e") (.int 0)]) rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.body rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.integrals := by
  let sample := fun s:String => if s="e" then 2 else (1:ℝ)
  intro valid
  have gs : ∀ c ∈ (rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.conditions ++ [.ne (.var "e") (.int 0)]), c.Holds FieldInterpretation.real sample := by norm_num [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  have hf : ∀ᶠ z in 𝓝 (1:ℝ), Defined FieldInterpretation.real (Function.update sample "x" z) rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.body := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at *
  have slopes : ∀ h ∈ rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.integrals, HasDerivAt ((fun (_ : String) (v : ℝ) => 4*v) h.1)
      (eval FieldInterpretation.real (Function.update sample "x" 1) h.2) 1 := by
    intro h hh
    simp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion] at hh
    rcases hh with rfl|rfl <;> convert (hasDerivAt_id' (1:ℝ)).const_mul 4 using 1 <;> norm_num [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  have hh := ((valid sample gs 1 hf).2 (fun (_ : String) (v : ℝ) => 4*v) slopes).2
  have got : HasDerivAt (fun v:ℝ => 2*(4*v)+(2^2:ℝ)⁻¹*(4*v)) 12 1 := by
    convert hh using 1 <;> norm_num [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero',assignmentWithIntegralValues]
  have actual := (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul 2).add (((hasDerivAt_id' (1:ℝ)).const_mul 4).const_mul ((2^2:ℝ)⁻¹))
  have no := got.unique actual
  norm_num at no

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_integer_exponents : ¬ rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.Holds .real := by
  intro h
  apply rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux
  intro ρ gs
  apply h ρ
  intro c hc
  exact gs c (List.mem_append_left _ hc)

end

section
open OSR OSR.Calculus

def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := [.gt (.int (-1)) (.var "p")] ++ [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

def Section01_01_02_06.sampleWithGivenACG (a c g : ℝ) (s : String) : ℝ :=
  if s="p" then -2 else if s="m" ∨ s="q" then 0 else
  if s="a" then a else if s="c" then c else if s="g" then g else 1

/-- `rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with conditions := [.gt (.int (-1)) (.var "p")] }

theorem Section01_01_02_06.rule_before_correction_applies_with_nonzero_integrand (a c g : ℝ) (ha : a+1≠0) :
    (∀ guard ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.conditions, guard.Holds .real (sampleWithGivenACG a c g)) ∧
    (∀ᶠ z in 𝓝 (1:ℝ), Defined .real (Function.update (sampleWithGivenACG a c g) "x" z) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.body) ∧
    eval .real (Function.update (sampleWithGivenACG a c g) "x" 1) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.body ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleWithGivenACG]
  · have cont : ContinuousAt (fun z : ℝ => a+z^2) 1 := by fun_prop
    filter_upwards [cont.eventually_ne (by simpa using ha)] with v hv
    simpa [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,sampleWithGivenACG] using hv
  · norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,FieldInterpretation.real,sampleWithGivenACG,ha]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section01_01_02_06.real_intValue_add_one {v : ℝ} {j : ℤ} (hj : intValue? v=some j) :
    intValue? (v+1)=some (j+1) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hj];simp)

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals
  intro env gs t hF
  have gp := gs _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions[0]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
  have gd := gs _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions[1]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
  norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at gp gd
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp] at h
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hq] at h
  have em := (intValue?_eq_some_iff _ _).1 hm
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have eqv := (intValue?_eq_some_iff _ _).1 hq
  have hm1 := Section01_01_02_06.real_intValue_add_one hm
  have hp1 := Section01_01_02_06.real_intValue_add_one hp
  have hq1 := Section01_01_02_06.real_intValue_add_one hq
  have nzp : env "p" + 1 ≠ 0 := by linarith
  have det : env "b"*env "c" - env "a"*env "d" ≠ 0 := by
    simpa [sub_eq_add_neg] using gd.2
  have ha := gd.1.1
  have hg := gd.1.2
  have point (x : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" x) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body) :
      (m<0 → env "g"*x≠0) ∧ (p<0 → env "a"+env "b"*x^2≠0) ∧
      (q<0 → env "c"+env "d"*x^2≠0) := by
    simpa [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hp,hq,and_assoc] using h
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hj
    subst j
    filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hp,hq,hp1]
    grind
  · filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm1,hp1,hq1,ha,hg,nzp,sub_eq_add_neg] at det ⊢
    grind
  · obtain ⟨ml,pa,qc⟩ := point t hF.self_of_nhds
    have hr := slopes _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals[0]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,FieldInterpretation.real,hm,hp1,hq] at hr
    have hpp : (p:ℝ)+1≠0 := ep ▸ nzp
    have ans := Toolkit.hasDerivAt_quadratic_binomial_powers_recurrence
      (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (env "g") t
      m p q (Φ "I1") ha hg det hpp ml pa qc (by convert hr using 1; rw [←em,←ep,←eqv]; ring)
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,hp,hq,hm1,hp1,hq1]
    convert ans using 1
    funext x
    rw [←ep]
    simp only [mul_inv_rev, sub_eq_add_neg]
    ring

end

section
open OSR OSR.Calculus

def rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ge (.int 0) (.var "m")]}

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

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux  : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have bound : env "m"≤0 := by
    have tmp := guards (rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at tmp
    rcases tmp with h|h <;> linarith
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm] at hs
  have vm := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq] at hs
  have vq := (intValue?_eq_some_iff _ _).1 hq
  have sm : intValue? (env "m"+(2:ℝ))=some (jm+(2:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have nonpos : jm≤0 := by exact_mod_cast (show (jm:ℝ)≤0 by rwa [←vm])
  constructor
  · intro j mem
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards [source] with z hz
      esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm,assignmentWithIntegralValues] at hz ⊢
      by_cases mm : jm=0
      · simp [mm]
      · have zh : z≠0 := by grind
        have gh : env "g"≠0 := by grind
        simp [zh,gh,zpow_ne_zero _ zh]
    · have h := (h1.const_mul (env "e")).add (h2.const_mul (env "f"*(env "g")^jm))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm] at hs
      apply (h.congr_deriv ?_).congr_of_eventuallyEq
      · filter_upwards [source] with z hz
        esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm,assignmentWithIntegralValues] at hz ⊢
        by_cases mm : jm=0
        · simp [mm]
        · have zz : z≠0 := by grind
          rw [mul_zpow]
          field_simp [zpow_ne_zero jm zz]
          exact Or.inl True.intro
      · esimp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,hp,hq,sm]
        have domain : jm<0 → t≠0 := by grind
        rw [Toolkit.zpow_add_two_of_defined t jm domain,mul_zpow]
        ring

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ¬ ReductionHolds I "x" rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals := by
  let sample := fun s:String => (1:K)
  let slope := fun hole:String=>eval I (Function.update sample "x" (0:K)) (if hole="I1" then rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals[0].2 else rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals[1].2)
  apply not_reductionHolds_of_result_undefined sample (0:K) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some] at *
  · intro j mem
    simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion] at mem
    rcases mem with rfl|rfl <;> simpa [slope,rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion] using (hasDerivAt_id (0:K)).const_mul _
  · projectNum [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some,assignmentWithIntegralValues]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .real := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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
/-- 1.1.2.6 #3: rewriting as the same integral. -/
theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #12: rewriting as the same integral. -/
theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.body rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.result
      rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #20: rewriting as the same integral. -/
theorem rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1126r11` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
    id := rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #11: raising `m` by 2. -/
theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions
      rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result
      rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * t) (m + 2) = P.pow (g * t) m * (g * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize P.pow (g * t) (m + 2) = W6 at *
  generalize P.pow (g * t) m = W7 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #1: the substitution `u = x^2` when `(m - 1) / 2` is an integer. -/
theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.result rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have he : t ^ (2 * k + 1) = (t ^ 2) ^ k * t := by
    rw [zpow_add₀ ht, zpow_mul, zpow_one]
    norm_cast
  rw [hk]
  refine ⟨⟨⟨⟨K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) k, K.defined_affine_nhds hA.self_of_nhds⟩,
    K.defined_affine_nhds hC.self_of_nhds⟩, K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  convert (h1.comp t (hasDerivAt_pow 2 t)).const_mul 2⁻¹ using 1
  · rfl
  rw [hm, K.pow_int, K.pow_int, he]
  push_cast
  field_simp

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed when `e^2 = g^2` or `f = 0`. -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hg⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #14: one factor of an integer power of `e + f x^2` is distributed when `e^2 = g^2` or
  `f = 0`. -/
theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.body
      rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, he, hg⟩ := hcs
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #13: the factor `e + f x^2` is distributed, with `g^2` for the release's `e^2`. -/
theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.conditions rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.body
      rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.result rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨⟨⟨⟨hX, hA⟩, hC⟩, ⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two m hX0]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q * key

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_real : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_complex : rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.6 #14: one factor of an integer power of `e + f x^2` is distributed, with `g^2`
  for the release's `e^2`. -/
theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.conditions rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.body
      rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_real : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.2.6 #7: raising the exponent of `a + b x^2` next to `e + f x^2`. -/
theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, ⟨ha, hg⟩, hs⟩ := hcs
  have h2 := (signs p).2 hp
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hX, hAi⟩, hC⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hAi⟩, hCi⟩, Or.inl ⟨⟨⟨ha, hg⟩, hs⟩, h2⟩⟩,
    Or.inl ⟨⟨ha, hs⟩, h2⟩⟩, ?_⟩⟩
  refine (((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul _).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).mul_const
      _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) q = V
  generalize hs' : b * c + -(a * d) = s at *
  generalize hz : a + b * t ^ 2 = z at hA0 ⊢
  generalize hw : c + d * t ^ 2 = w at hC0 ⊢
  field_simp
  subst hs' hz hw
  ring

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

/-- 1.1.2.6 #19: at `g = -1`, `m = -1/2`, `a = c = e = f = 1`, `b = d = p = q = 0` and `x = -1` the
integrand contains `(g x)^m`, a power of `1`, but the second integral contains a power of `x`. -/
theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_not_holds_real :
    ¬rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c :=
    by
    simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body := by
    simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update]
    exact ⟨(gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun x h => Or.inl h,
      Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.real, FieldInterpretation.real,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℝ) = 2 * k)
    omega
  exact hG.elim (by norm_num) hk

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_not_holds_complex :
    ¬rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "p" ∨ s = "q" then 0 else
    if s = "g" then -1 else if s = "m" then -1 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.body := by
    simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    exact ⟨(continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by simp))).mono fun x h => Or.inl h, Filter.Eventually.of_forall fun x => Toolkit.pow_two_defined_or x _⟩
  have hG := ((h env hcs (-1) hF).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).self_of_nhds
  simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, env,
      PowerExtension.complex, FieldInterpretation.complex,
      Function.update] at hG
  have hk : ¬∃ k : ℤ, (-1 / 2 + 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    have h2 : (3 : ℤ) = 2 * k := by exact_mod_cast (by rw [← hk]; norm_num : (3 : ℂ) = 2 * k)
    omega
  exact hG.elim (by simp [Complex.mem_slitPlane_iff]) hk

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * b * g * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * g * (p + 1) = 2 * a * b * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H1)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * b * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := g * x) (e := m + 2) (r := P.pow (g * x) m * (g * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * g ^ 2 * (m + 1) = a * (m + 1) * g ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul
      (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)]}

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : b * g * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + 2 * (p + q + 1) + 1) = b * g * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (H10)
  have hn2 : b * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + 2 * (p + q + 1) + 1) = b * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (H4) (H10)
  refine ⟨⟨⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H13⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
      (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)]}

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * d * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * d * (m + 2 * (p + q + 1) + 1) = b * d * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H6)) (H10)
  refine ⟨⟨⟨hp7.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination g * h)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : m + 2 * (p + q + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real
