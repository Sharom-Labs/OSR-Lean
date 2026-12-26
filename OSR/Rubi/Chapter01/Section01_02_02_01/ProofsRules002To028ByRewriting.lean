module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrinomialProducts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_01Rule021QuarticPowerRewriting.conditions
    rubi01_02_02_01Rule021QuarticPowerRewriting.body rubi01_02_02_01Rule021QuarticPowerRewriting.result rubi01_02_02_01Rule021QuarticPowerRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  obtain ⟨k,hk⟩ := (guards (.int (.var "p")) (by simp [rubi01_02_02_01Rule021QuarticPowerRewriting])).2
  change I.toInt? (env "p") = some k at hk
  have hP : env "p" = (k:K) := (I.toInt?_eq _ _).1 hk
  have h2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have h4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2k : I.toInt? (2*env "p")=some (2*k) := (I.toInt?_eq _ _).2 (by rw [hP];push_cast;ring)
  have fact (z:K) : env "b"*z^2+env "c"*z^4=z^2*(env "b"+env "c"*z^2) := by ring
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    simp [rubi01_02_02_01Rule021QuarticPowerRewriting,Defined,eval,h2,h4,hk] at hz
    simp [Defined,eval,h2,h2k,hk]
    by_cases sign : k<0
    · have h := hz sign
      rw [fact] at h
      have nb := right_ne_zero_of_mul h
      have zz : z≠0 := by intro eq;subst z;simp at h
      simp_all
    · simp [sign,show ¬ 2*k<0 by omega]
  · simp [rubi01_02_02_01Rule021QuarticPowerRewriting,eval,h2,h4,hk,h2k]
    rw [fact,mul_zpow]
    norm_cast
    rw [zpow_mul]
    norm_num

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule021QuarticPowerRewriting.Holds .real := rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_01Rule021QuarticPowerRewriting.Holds .complex := rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate : CalculusRule := {rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution with
  id := rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.id++"Nondegenerate"
  conditions := []++[.ne (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.integerExpression 0)]}

theorem rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate.Holds .real := by
  intro env guards t src
  have nc : env "c"≠0 := by
    have H := (guards (.ne (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution])).2.2
    simpa [eval] using H
  let b := env "b"
  let c := env "c"
  have pos := (Toolkit.integrand_defined_iff_quartic_binomial_pos env t).mp src.self_of_nhds
  have s0 : Toolkit.sqrtOfQuarticBinomialValue b c t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have t0 : t≠0 := by intro eq; simp [Toolkit.quarticBinomialValue,eq] at pos
  have nz : 1-b*Toolkit.xOverSqrtOfQuarticBinomialValue b c t^2≠0 := by
    intro eq
    have hh := Toolkit.quartic_substitution_identity b c t pos
    rw [eq,zero_mul] at hh
    exact mul_ne_zero nc (pow_ne_zero _ t0) hh.symm
  have Tval : substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t=Toolkit.xOverSqrtOfQuarticBinomialValue b c t := by
    simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,substitutedValueAt,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Toolkit.xOverSqrtOfQuarticBinomialValue,Toolkit.sqrtOfQuarticBinomialValue,Toolkit.quarticBinomialValue,b,c]
  have Hd : HasDerivAt (Toolkit.quarticBinomialValue b c) (2*b*t+4*c*t^3) t := by
    convert (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)) using 1
    · rfl
    · norm_num
      ring
  have Hs := (Real.hasDerivAt_sqrt pos.ne').comp t Hd
  have Ht := (hasDerivAt_id' t).mul (Hs.inv s0)
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [src] with x hx
      intro g eq
      simp only [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simpa [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,Defined] using hx
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t), Defined FieldInterpretation.real (Function.update env "x" u) _root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared
      rw [Tval]
      have cv : ContinuousAt (fun x:ℝ => 1-b*x^2) (Toolkit.xOverSqrtOfQuarticBinomialValue b c t) := by fun_prop
      filter_upwards [cv.eventually_ne nz] with x hn
      simpa [Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_neg_one,sub_eq_add_neg,b] using hn
  · intro Φ deriv
    have slope := deriv ("I1",_root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared) (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution])
    change HasDerivAt (Φ "I1") (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t)) _root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared) (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t) at slope
    rw [Tval] at slope
    simp [eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_neg_one] at slope
    refine ⟨Eventually.of_forall (fun _ => by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,Defined]),?_⟩
    have der := (slope.comp t Ht).neg
    convert der using 1
    · funext y
      simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Toolkit.xOverSqrtOfQuarticBinomialValue,Toolkit.sqrtOfQuarticBinomialValue,Toolkit.quarticBinomialValue,b,c]
    · simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one]
      change (Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹ = -((1 + -(b*Toolkit.xOverSqrtOfQuarticBinomialValue b c t^2))⁻¹ * ((Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹ + t*(-((Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹*(2:ℝ)⁻¹*(2*b*t+4*c*t^3))/(Toolkit.sqrtOfQuarticBinomialValue b c t)^2)))
      have sq : Toolkit.sqrtOfQuarticBinomialValue b c t ^ 2 = b*t^2+c*t^4 := Real.sq_sqrt pos.le
      rw [←sub_eq_add_neg]
      field_simp
      nlinarith [Toolkit.quartic_substitution_identity b c t pos, sq]

end

section
open OSR OSR.Calculus

def rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting with
  id := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at doubled
  have rel := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn,dbln,dblp,dn2] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  rw [zpow_two_mul_eq_sq z jn] at source ⊢
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") (z^jn) jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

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
open OSR OSR.Calculus

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a") (.int (0))), .or (.int (.var "p")) (.gt (.var "d") (.int (0))), .or (.int (.var "p")) (.gt (.int (0)) (.var "c"))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting with
  id := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .or (.int (.var "p")) (.gt (.var "a") (.int (0))), .or (.int (.var "p")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ud := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have ue := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[6] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ue
  have twon := gs rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hp,(intValue?_eq_some_iff _ _).1 hq];push_cast;ring)
  project [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "b")*(z^jn)+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [zpow_two_mul_eq_sq]
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := Section01_01_02_08.real_zpow_mul_zpow_of_factorization (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.body rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have ud := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have ue := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ue
  have twon := gs rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at twon
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp] at source
  rcases hq : intValue? (env "q") with _|jq
  · project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq] at source
  have dbl : intValue? (2*env "n")=some (2*jn) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hn];push_cast;ring)
  have h2n : intValue? (env "n2")=some (2*jn) := by rwa [twon]
  have hsum : intValue? (env "p"+env "q")=some (jp+jq) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hp,(intValue?_eq_some_iff _ _).1 hq];push_cast;ring)
  project [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hn,hp,hq,h2n,hsum] at source ⊢
  have fac : ((env "a")+(env "c")*z^(2*jn))=((env "d")+(env "e")*(z^jn))*((env "a")*(env "d")⁻¹+(env "c")*(env "e")⁻¹*(z^jn)) := by
    rw [zpow_two_mul_eq_sq]
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") 0 (env "c") (env "d") (env "e") (z^jn) ud ue (by linear_combination rel)
  obtain ⟨nd,nr,val⟩ := Section01_01_02_08.real_zpow_mul_zpow_of_factorization (w) _ _ _ jp jq fac (by grind) (by grind)
  grind

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real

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
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_applies_somewhere_real_with_nonzero_integrand : Toolkit.RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real rubi01_02_02_01Rule022SqrtQuarticClosedForm := by
  let sample : String → ℝ := fun _ => 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]; positivity
  · projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]

theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_with_any_added_conditions (extra : List Condition) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rubi01_02_02_01Rule022SqrtQuarticClosedForm.conditions ++ extra,c.Holds FieldInterpretation.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" z) rubi01_02_02_01Rule022SqrtQuarticClosedForm.body) :
    ¬ ({rubi01_02_02_01Rule022SqrtQuarticClosedForm with conditions := rubi01_02_02_01Rule022SqrtQuarticClosedForm.conditions ++ extra} : CalculusRule).Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined env t gs src
  projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_integer_exponents : ¬ rubi01_02_02_01Rule022SqrtQuarticClosedForm.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := rubi01_02_02_01Rule022SqrtQuarticClosedForm_applies_somewhere_real_with_nonzero_integrand
  exact rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_with_any_added_conditions [] env 1 (by simpa using gs) src

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #28: rewriting as the same integral. -/
theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.body rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1221c26` with the condition `b ≠ 0`. -/
def rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_01Rule026QuarticPowerReduction with
    id := rubi01_02_02_01Rule026QuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.1 #26: raising `p` by 1. -/
theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.body
        rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.result
      rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate, rubi01_02_02_01Rule026QuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x ^ 2 = 0 ∨ P.powDefined (x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬p + 1 = 0) ∧ ¬x = 0 ∨ P.powDefined (2 * b * (p + 1) * x) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem Section01_02_02_01.real_powDefined_factors_of_powDefined_mul (a c z p : ℝ) (ha : FieldInterpretation.real.lt 0 a) (hc : FieldInterpretation.real.lt 0 c)
    (h : PowerExtension.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.real.lt 0 (a * c⁻¹) ∧ PowerExtension.real.powDefined z p ∧
      PowerExtension.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [FieldInterpretation.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem Section01_02_02_01.complex_powDefined_factors_of_powDefined_mul (a c z p : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hc : FieldInterpretation.complex.lt 0 c)
    (h : PowerExtension.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    FieldInterpretation.complex.lt 0 (a * c⁻¹) ∧ PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem Section01_02_02_01.complex_sq_pos_and_neg_div_pos (a d s : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (hd : FieldInterpretation.complex.lt d 0) (hs : FieldInterpretation.complex.lt 0 s) :
    FieldInterpretation.complex.lt 0 (a ^ 2) ∧ FieldInterpretation.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.sq_pos_and_neg_div_pos_of_signs a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A positive constant factor comes out of a power. -/
theorem Section01_02_02_01.real_pow_pos_mul (r z p : ℝ) (hr : FieldInterpretation.real.lt 0 r)
    (h : PowerExtension.real.powDefined (r * z) p) : PowerExtension.real.powDefined z p ∧
      PowerExtension.real.pow (r * z) p = PowerExtension.real.pow r p * PowerExtension.real.pow z p ∧
      PowerExtension.real.powDefined r⁻¹ (-p) ∧ PowerExtension.real.pow r⁻¹ (-p) = PowerExtension.real.pow r p := by
  simp only [FieldInterpretation.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem Section01_02_02_01.complex_pow_pos_mul (r z p : ℂ) (hr : FieldInterpretation.complex.lt 0 r)
    (h : PowerExtension.complex.powDefined (r * z) p) : PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.pow (r * z) p = PowerExtension.complex.pow r p * PowerExtension.complex.pow z p ∧
      PowerExtension.complex.powDefined r⁻¹ (-p) ∧
      PowerExtension.complex.pow r⁻¹ (-p) = PowerExtension.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerDerivativeLaws.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The factors of #10 over `ℝ`: `c / e^2 < 0`, so they cannot both be negative. -/
theorem Section01_02_02_01.real_pow_mul_of_linear_factors (a c d e y p : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (h1 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt 0 a)
    (h2 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt 0 d)
    (h3 : (∃ k, FieldInterpretation.real.toInt? p = some k) ∨ FieldInterpretation.real.lt c 0)
    (h : PowerExtension.real.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
    PowerExtension.real.powDefined (d + e * y) p ∧ PowerExtension.real.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
      PowerExtension.real.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
        PowerExtension.real.pow (d + e * y) p * PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
  have h0 := PowerDerivativeLaws.real.ne_zero _ _ h
  by_cases hk : ∃ k, FieldInterpretation.real.toInt? p = some k
  · obtain ⟨k, hk⟩ := hk
    obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
    refine ⟨PowerDerivativeLaws.real.int_defined _ k (left_ne_zero_of_mul h0),
      PowerDerivativeLaws.real.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
    simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · have ha := h1.resolve_left hk
    have hd1 := h2.resolve_left hk
    have hc := h3.resolve_left hk
    simp only [FieldInterpretation.real] at ha hd1 hc
    have hm : 0 < (d + e * y) * (a * d⁻¹ + c * e⁻¹ * y) :=
      h.resolve_right fun ⟨_, k, hk'⟩ => hk ⟨k, (FieldInterpretation.real.toInt?_eq _ _).2 hk'⟩
    have hz : 0 < d + e * y := by
      by_contra hz
      push Not at hz
      have e1 : a * d⁻¹ + c * e⁻¹ * y =
          a * d⁻¹ + (-c) * (e ^ 2)⁻¹ * d + (-c) * (e ^ 2)⁻¹ * (-(d + e * y)) := by
        field_simp; ring
      have h4 : 0 < (-c) * (e ^ 2)⁻¹ := mul_pos (by linarith) (by positivity)
      have : 0 ≤ a * d⁻¹ + c * e⁻¹ * y := by
        rw [e1]
        have := mul_nonneg h4.le (by linarith : 0 ≤ -(d + e * y))
        positivity
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    have hw := pos_of_mul_pos_right hm hz.le
    exact ⟨Or.inl hz, Or.inl hw, Real.mul_rpow hz.le hw.le⟩

omit [CharZero 𝕜] in
/-- #10: `a + b x^n + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 - b d e + a e^2 =
  0`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (split' : ∀ a c d e y p : 𝕜, d ≠ 0 → e ≠ 0 → ((∃ k, I.toInt? p = some k) ∨ I.lt 0 a) →
      ((∃ k, I.toInt? p = some k) ∨ I.lt 0 d) → ((∃ k, I.toInt? p = some k) ∨ I.lt c 0) →
      P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p →
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, h3, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split := fun y => split' a c d e y p hd he h1 h2 h3
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Section01_02_02_01.real_pow_mul_of_linear_factors

omit [CharZero 𝕜] in
/-- #11: `a + c x^(2 n) = (d + e x^n) (a / d + c x^n / e)` when `c d^2 + a e^2 = 0`. -/
theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.conditions rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.body
      rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.result rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hrel, h1, h2, hd, he⟩ := hcs
  obtain ⟨⟨hN, hD⟩, -, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) (hx : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination -P.pow x n * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * P.pow x n) q)
      (h₂ : P.powDefined (d + e * P.pow x n) p) := by
    simpa using combine _ p q 1 h₂ h₁
  have hA' := (hN.and hA).mono fun x h => split (P.pow x n) (eA x h.1 ▸ h.2)
  refine ⟨⟨⟨hN, (hD.and hA').mono fun x h => (hs x h.1 h.2.1).1⟩, ⟨Or.inl hd, Or.inl he, hN⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t hN.self_of_nhds,
    hA'.self_of_nhds.2.2]
  ring

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears Section01_02_02_01.real_powDefined_factors_of_powDefined_mul

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears Section01_02_02_01.complex_powDefined_factors_of_powDefined_mul

/-- #3 with its nondegeneracy condition: at `a = n = u = 1`, `b = c = p = 0`, the integrand is `1`,
but the integral contains a power of `0`. -/
theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_not_holds_real :
    ¬rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env,
      Function.update] at hI

/-- The same constants over `ℂ`. -/
theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update] at hI

/-- #10 over `ℂ`: at `a = d = n = u = 1`, `b = 2 i`, `c = -1`, `e = i`, `p = 1/2` and `q = 0`, the
  rule
claims `sqrt (z^2) = sqrt z * sqrt z` for `z = 1 + i x`, which fails at `z = -1 + i`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "b" then 2 * Complex.I else if s = "c" then -1 else
    if s = "e" then Complex.I else if s = "n2" then 2 else if s = "p" then 1 / 2 else
    if s = "q" then 0 else 1
  let t : ℂ := 1 + 2 * Complex.I
  have hI2 := Complex.I_mul_I
  have ht : t ≠ 0 := fun h => by simpa [t] using congrArg Complex.re h
  have hz : 1 + Complex.I * t = -1 + Complex.I := by simp only [t]; linear_combination 2 * hI2
  have hz0 : 1 + Complex.I * t ≠ 0 := fun h => by simpa [hz] using congrArg Complex.im h
  have hw : 1 + 2 * Complex.I * t + -t ^ 2 = -2 * Complex.I := by simp only [t]; ring
  have hcs : ∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by linear_combination -2 * hI2⟩
  have hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.body := by
    simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
    have hc : ContinuousAt (fun x : ℂ => 1 + Complex.I * x) t := by fun_prop
    have hc' : ContinuousAt (fun x : ℂ => 1 + 2 * Complex.I * x + -x ^ 2) t := by fun_prop
    exact ⟨⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩,
      (hc.eventually_ne hz0).mono fun x h => Or.inr ⟨h, 0, by simp⟩⟩,
      ⟨hx.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hx.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩,
      (hc'.eventually (Complex.isOpen_slitPlane.eventually_mem
        (by change 1 + 2 * Complex.I * t + -t ^ 2 ∈ _; rw [hw]; simp
          [Complex.mem_slitPlane_iff]))).mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" t) i.2) t := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" t)
      ((rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have h1 := hΦ _ List.mem_cons_self
  have hG := ((h env hcs t hF).2 Φ hΦ).2
  simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hG h1
  have he := hG.unique h1
  have hi : 1 + -(Complex.I ^ (-1 : ℂ) * t) = 1 + Complex.I * t := by
    rw [Complex.cpow_neg_one, Complex.inv_I]
    ring
  rw [hi, hw, hz, ← sq, Complex.cpow_ofNat_inv_pow] at he
  have hp : 0 ≤ ((-2 * Complex.I) ^ (2⁻¹ : ℂ)).re := by
    have ha : (Complex.log (-2 * Complex.I) * 2⁻¹).im = (-2 * Complex.I).arg / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
      ring
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.exp_re, ha]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg (-2 * Complex.I)]
    · linarith [Complex.arg_le_pi (-2 * Complex.I)]
  rw [he] at hp
  norm_num at hp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule023QuarticPowerReduction.conditions rubi01_02_02_01Rule023QuarticPowerReduction.body rubi01_02_02_01Rule023QuarticPowerReduction.result rubi01_02_02_01Rule023QuarticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Rule023QuarticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule023QuarticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hr1 := L.root_of_half _ _ (k1 + 1) hF (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hn2 : b + c * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination x ^ 2 * h)
  have hb1 : (b * x ^ 2 + c * x ^ 4) ^ k1 = (x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1 := by
    rw [show b * x ^ 2 + c * x ^ 4 = x ^ (2 : ℤ) * (b + c * x ^ 2) by rw [zpow_ofNat]; ring,
        mul_zpow, ← zpow_mul x, show (2 : ℤ) * k1 = 2 * k1 by ring, hz1]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (b
      * x ^ 2 + c * x ^ 4) 2 * ((x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1)) k1 hF
      (by ring) (by rw [hb1])
  have hz2 : x ^ (2 * k1 + 2) = (x ^ k1) ^ 2
      * x ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 2 (by ring) (by simp only [zpow_ofNat])
  have hz3 : (b + c * x ^ 2) ^ (k1 + 1) = (b + c * x ^ 2) ^ k1 * (b + c
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hb2 : (b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (x ^ k1) ^ 2 * x ^ 2 * ((b + c * x ^ 2) ^ k1
      * (b + c * x ^ 2)) := by
    rw [show b * x ^ 2 + c * x ^ 4 = x ^ (2 : ℤ) * (b + c * x ^ 2) by rw [zpow_ofNat]; ring,
        mul_zpow, ← zpow_mul x, show (2 : ℤ) * (k1 + 1) = 2 * k1 + 2 by ring, hz2, hz3]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1) (r := I.root (b
      * x ^ 2 + c * x ^ 4) 2 * ((x ^ k1) ^ 2 * x ^ 2 * ((b + c * x ^ 2) ^ k1 * (b + c
      * x ^ 2)))) (k1 + 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 + -1) (r := I.root (b * x ^ 2 + c * x ^ 4) 2
      * ((x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1)) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by ring) (by rw [hb1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : x ^ 2 ≠ 0 := by
    rw [show x ^ 2 = x ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hn4 : 4 * (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 3 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn5 : c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) * x ^ 3 ≠ 0 := by
    rw [show c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) * x ^ 3 = c * (4 * (k1 : 𝕜) + 3)
        * x ^ 3 by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (H2) (hn4)) (pow_ne_zero _ hn1)
  have hn6 : c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) ≠ 0 := by
    rw [show c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) = c * (4 * (k1 : 𝕜) + 3) by (field_simp; ring)]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨hp2.1, hn5⟩, hn6⟩, ?_⟩
  have hn7 : 4 * ((k1 : 𝕜) + 1 / 2) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.root (b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (b + c * x ^ 2) ^ k1 = X3 at *
  generalize eD1 : 4 * ((k1 : 𝕜) + 1 / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_real : rubi01_02_02_01Rule023QuarticPowerReduction.HoldsForAllExponents .real := rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_complex : rubi01_02_02_01Rule023QuarticPowerReduction.HoldsForAllExponents .complex := rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_real_integer_exponents : rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution, rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate, Toolkit.variableExpression, Toolkit.integerExpression]) (by simp)
    rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule026QuarticPowerReduction_holds_complex : rubi01_02_02_01Rule026QuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule026QuarticPowerReduction, rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_01Rule026QuarticPowerReduction_holds_real : rubi01_02_02_01Rule026QuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule026QuarticPowerReduction, rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule002TrinomialPowerRewriting.conditions rubi01_02_02_01Rule002TrinomialPowerRewriting.body rubi01_02_02_01Rule002TrinomialPowerRewriting.result rubi01_02_02_01Rule002TrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule002TrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hn2 : 2 * P.pow x n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
        * c + b) * ((2 * P.pow x n * c + b) / (4
        * c)) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : (2 * P.pow x n * c + b) ^ (2 * k1) = ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat,
      pow_zero, mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow x n * c + b) ^ k1) ^ 2
      * (((2 : 𝕜) ^ k1) ^ 2)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
          * c + b) ^ (2 : ℤ) * (2 : 𝕜) ^ (-2 : ℤ)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (2 * P.pow x n * c + b), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + c * P.pow x n = (1 / 2) * (2 * P.pow x n * c + b) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp4 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * P.pow x n) (e := 2 * (k1 : 𝕜)) (r := ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * P.pow x n = (2 * P.pow x n * c + b)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨H7, hp4.1⟩, ⟨hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  ring

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule002TrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_complex : rubi01_02_02_01Rule002TrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.conditions rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.body rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.result rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨-, hq, ha, hd, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have h6 : a + c * x ^ 4 = a * ((1 + e * x ^ 2 * d⁻¹) * (1 + -1 * e * x ^ 2 * d⁻¹)) := by
    field_simp
    linear_combination x ^ 4 * hq
  rw [h6] at h1 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_mul_eq_root_mul_root _ _ ha h1
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_mul_of_positive_weighted_sum (1 + e * x ^ 2 * d⁻¹) (1 + -1 * e * x ^ 2 * d⁻¹) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  rw [h10, h12.2 h9] at h0 ⊢
  have h15 := left_ne_zero_of_mul h0
  have h16 := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h17 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h18 : d + e * x ^ 2 = d * I.root (1 + e * x ^ 2 * d⁻¹) 2 ^ 2 := by
    rw [L.root_sq _ h13]; field_simp
  rw [h18]
  exact ⟨⟨⟨hd, h13⟩, ⟨hd, h14⟩, h17⟩, ⟨(L.root_of_pos a ha).1, h15⟩, by field_simp⟩

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .complex := rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, hq2, -, ⟨k, hk⟩, hu, -, he, -, -, -, -, hc0⟩ := hc
  obtain ⟨⟨h1, h2⟩, ⟨-, h3⟩, h4⟩ := hF
  have hx := L.pow.ne_zero _ _ h2
  have p0 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 h1 rfl (by push_cast; ring)
    (by simp)
  rw [p0.2] at h4 ⊢
  have h5 := L.pow.ne_zero _ _ h4
  generalize P.pow x n = X at *
  have hq3 : c * d ^ 2 = a
      * e ^ 2 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) (by
    linear_combination (2 * c * d + b * e) * hq2 + e ^ 2 * hq1)
  have e1 : (a + b * X + c * X ^ 2) * e ^ 2 = c * (d + e * X) ^ 2 := by
    linear_combination -hq3 - e * X * hq2
  obtain rfl : q = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have p1 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := (e ^ (2 : ℕ)) ^ k) (2
      * k) he (by push_cast; ring) (by exact_mod_cast zpow_mul e 2 k)
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := ((d + e * X) ^ (2 : ℕ)) ^ k) (2
      * k) hx (by push_cast; ring) (by exact_mod_cast zpow_mul (d + e * X) 2 k)
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p4 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h4 rfl (by push_cast; ring) rfl
  have h6 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, zpow_one]
  refine ⟨⟨⟨h1, p0.1⟩, p4.1⟩, ⟨p1.1, p3.1, h6⟩, ?_⟩
  have e2 : (e ^ 2) ^ k * (a + b * X + c * X ^ 2) ^ k = c ^ k * ((d + e * X) ^ 2) ^ k := by
    rw [← mul_zpow, ← mul_zpow, ← e1, mul_comm]
  generalize ((d + e * X) ^ 2) ^ k = s at *
  generalize (a + b * X + c * X ^ 2) ^ k = t at *
  generalize c ^ k = r at *
  generalize P.pow (a + b * X + c * X ^ 2) p = w at *
  field_simp
  linear_combination w * e2

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition n2 = 2 n is added, which the result assumes, and n, n2, and q are free of x, as in 1.2.2.1 #4. -/
def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "c") (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))))))]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202177
  description := "Rubi 4.17.3.0 1.2.2.1 #5"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#5"

/-- The heads `rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.conditions rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.body
      rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.result rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hb, hd, ⟨k, hk⟩, hc0, he⟩ := hc
  obtain ⟨⟨hu, hx, hE⟩, hx2, hT⟩ := hF
  have hq : q = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hE0 := L.pow.ne_zero _ _ hE
  have h2 := L.pow_two_mul hx
  have e1 := L.pow_eq_of_zpow_eq (e := q) (2 * k + 1) hE0 hq rfl
  have e2 := L.pow_eq_of_zpow_eq (e := q + -1 * 1) (2 * k) he (by rw [hq]; push_cast; ring) rfl
  have e3 := L.pow_eq_of_zpow_eq (e := (q + -1 * 1) * 2⁻¹) k hc0 hk rfl
  have e4 := L.shift 1 k hT rfl (e := p + (q + -1 * 1) * 2⁻¹) (by rw [hk]; push_cast; ring) rfl
  have hck : c ^ k ≠ 0 := zpow_ne_zero k hc0
  refine ⟨⟨⟨hu, hx⟩, hx2, e4.1⟩, ⟨e2.1, e3.1, by rw [e3.2]; exact hck⟩, ?_⟩
  rw [e1.2, e2.2, e3.2, e4.2, zpow_one, h2]
  generalize P.pow x n = X at *
  have h4 : c * d ^ 2 = a * e ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) ?_
    linear_combination (2 * c * d + b * e) * hd + e ^ 2 * hb
  have h5 : e ^ 2 * (a + b * X + c * X ^ 2) = c * (d + e * X) ^ 2 := by
    linear_combination -h4 - e * X * hd
  have h6 : e ^ (2 * k) * (a + b * X + c * X ^ 2) ^ k = c ^ k * (d + e * X) ^ (2 * k) := by
    rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, ← mul_zpow, ← mul_zpow]
    exact congrArg (· ^ k) h5
  rw [zpow_add_one₀ hE0]
  generalize P.pow (a + b * X + c * X ^ 2) p = V
  generalize (a + b * X + c * X ^ 2) ^ k = T at h6 ⊢
  generalize (d + e * X) ^ (2 * k) = D at h6 ⊢
  generalize e ^ (2 * k) = G at h6 ⊢
  field_simp
  linear_combination (I.ext.fn "u" [x] * V) * h6

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
