module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule011XPowerTimesBinomialPowerTimesBinomialReduction
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule022XPowerTimesBinomialPowerTimesBinomialSquaredReduction
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule023XPowerTimesBinomialPowerTimesBinomialSquaredReduction
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.ProportionalFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0] at sourceW
    normalise [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hp,hq,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus

def rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion with
  id := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.id ++ "Nondegenerate", conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents  (I : FieldInterpretation K) (root_sq : ∀u, I.rootDefined u 2 → (I.root u 2)^2=u) : ReductionHolds I "x" rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.conditions rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.body rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.result rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "b") ≠ 0 := by
    have H := guards (rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((1:K)*((env "b")⁻¹)))).add (h2.const_mul (((-1):K)*((env "a")*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate,rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,im,i2,i4]
        obtain ⟨⟨he,_⟩,ha,hb⟩ := hs
        have sq := root_sq _ he
        generalize eA : I.root (env "a"+env "b"*t^4) 2 = A at ha sq ⊢
        generalize eB : I.root (env "c"+env "d"*t^4) 2 = B at hb ⊢
        field_simp [ha,hb,guard]
        linear_combination -sq

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.Holds .real := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _ (fun _ hu => Real.sq_sqrt hu.2)

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.Holds .complex := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents _ (fun u _ => by show ComplexFunctions.sqrt u ^ 2 = u; exact Complex.cpow_ofNat_inv_pow u 2)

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

theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.body rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4] from tmp
  have branches : env "m"=env "n" ∨ env "m"=2*env "n" + -1 := by
    have tmp := guards (rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4] from tmp
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn] at hs
  have vn := (I.toInt?_eq _ _).1 hn
  have sm : I.toInt? (env "m"+ -env "n")=some (jm-jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  have cases : jm=jn ∨ jm=2*jn-1 := by
    rcases branches with h|h
    · left; exact_mod_cast (vm.symm.trans (h.trans vn))
    · right
      exact_mod_cast (show (jm:K)=2*(jn:K)-1 by rw [←vm,←vn,h];ring)
  constructor
  · intro j mem
    esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h ⊢
    all_goals
      have drop := (Toolkit.zpow_eq_zpow_sub_mul_zpow z jm jn (by grind) cases).1
      grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm,assignmentWithIntegralValues,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,hn,sm]
        obtain ⟨_,_,ha,hb⟩ := hs
        rw [(Toolkit.zpow_eq_zpow_sub_mul_zpow t jm jn (by grind) cases).2]
        generalize eA : env "a"+env "b"*t^jn=A at ha ⊢
        generalize eB : env "c"+env "d"*t^jn=B at hb ⊢
        generalize eD : env "b"*env "c"+ -(env "a"*env "d")=Dval at det ⊢
        field_simp [ha,hb,det]
        subst A B Dval
        ring

theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_real_integer_exponents : rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.Holds .real := rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.Holds .complex := rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.4 #64: rewriting as the same integral. -/
theorem rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.conditions
      rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.body rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.result
      rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated_holds_real : rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated_holds_complex : rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule072XPowerTimesTwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q at *
  obtain ⟨rfl, k, rfl⟩ := hc
  obtain ⟨⟨hm, hn, hA⟩, -, hC⟩ := hF
  have hC0 := L.pow.ne_zero _ _ hC
  have en : -1 * n = -n := by ring
  rw [en, L.pow_neg hn] at hC0
  have hX := L.pow_ne hn
  have he : d + c * P.pow x n = P.pow x n * (c + d * (P.pow x n)⁻¹) := by field_simp; ring
  have hY : d + c * P.pow x n ≠ 0 := he ▸ mul_ne_zero hX hC0
  obtain ⟨m1, m2⟩ := L.alg.mul_int x n k hn
  have e3 : m + -1 * n * (k : 𝕜) = m + n * ((-k : ℤ) : 𝕜) := by push_cast; ring
  obtain ⟨n1, n2⟩ := L.alg.mul_int x n (-k) hn
  obtain ⟨a1, a2⟩ := L.alg.add x m _ hm n1
  refine ⟨⟨⟨by rw [e3]; exact a1, hn, hA⟩, hn, (L.pow_int_defined_iff_ne_zero k).2 hY⟩, ?_⟩
  rw [e3, en, L.pow_neg hn, a2, n2, he, L.pow_int, L.pow_int, mul_zpow, zpow_neg]
  have hZ := zpow_ne_zero k hX
  field_simp

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower
  _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate
  _root_.OSR.Rubi.rubi01_01_03_04Rule022XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Rule023XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate
  _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero
  _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionDenominator
  _root_.OSR.Rubi.rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator
  _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_03_04.real_root_sq (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2) :
    FieldInterpretation.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem Section01_01_03_04.complex_root_sq (u : ℂ) (_ : FieldInterpretation.complex.rootDefined u 2) :
    FieldInterpretation.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #57: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.body
      rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, K.pow_int] at *
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (M + 2)
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i2, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_real : rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_complex : rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule057XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- Release #70: partial fractions in `x^n`. -/
theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.body
      rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hm⟩ := hcs
  obtain ⟨-, hN, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ c + d * P.pow x n ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have hp (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (m + -n) ∧ P.pow x m = P.pow x (m + -n) * P.pow x n := by
    have hx := K.ne_zero _ _ h
    rcases hm with rfl | rfl
    · have h0 := K.int_defined x 0 hx
      have h1 := K.pow_int x 0
      rw [Int.cast_zero] at h0 h1
      rw [add_neg_cancel, h1, zpow_zero, one_mul]
      exact ⟨h0, rfl⟩
    · rw [show 2 * n + -1 + -n = n + -1 by ring, show 2 * n + -1 = n + n * ((1 : ℤ) : 𝕜) + -1 by
        push_cast; ring, K.pow_add_neg_one _ hx, K.pow_add_neg_one _ hx, (combine x n n 1 h h).2,
        zpow_one]
      exact ⟨K.defined_add_neg_one h, by ring⟩
  have hM := hN.mono fun x h => (hp x h).1
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hM, hN, hz.mono fun x h => Or.inl h.1⟩, hM, hN, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add (h2.const_mul (c * (b * c + -(a * d))⁻¹))
    using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [(hp t hN.self_of_nhds).2]
  generalize P.pow t (m + -n) = X
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_real : rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- Release #55: `x^4 = ((a + b x^4) - a) / b` next to two square roots. -/
theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.conditions rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.body
      rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.result rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, I.root (a + b * x ^ 4) 2 ≠ 0 ∧ I.root (c + d * x ^ 4) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hR0, hQ0⟩ := hz.self_of_nhds
  have hR2 := root _ hR.self_of_nhds
  refine ⟨⟨⟨hR, hQ, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul b⁻¹).add (h2.const_mul (-(a * b⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (a + b * t ^ 4) 2 = R at *
  generalize I.root (c + d * t ^ 4) 2 = Q at *
  field_simp
  linear_combination -hR2

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_real : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_03_04.real_root_sq

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_03_04.complex_root_sq

theorem rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.x rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.conditions rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.body rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.result
      rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.integrals rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "v0" "v1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0)
    rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    .of_linear_substitution (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution .real :=
  rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

/-- An affine coordinate change needs only the integral monomial order and nonzero slope. -/
def rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitution with
    id := "integration.rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:67"
    conditions := [.int (.var "m"),
      .ne (.var "v1") (.int 0)] }

private theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (_A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.x rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.conditions rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.body rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.result
      rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.integrals rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine_pow K "v0" "v1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 1) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 0) rfl))
    fun env hc hb v => .mul_right (.mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 0)
    rfl))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    .of_linear_substitution (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope .real :=
  rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule077XPowerTimesTwoPowersOfBinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 1) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl))) trivial rfl)))
    (.var rfl) (by decide))

theorem rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule063XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion, rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_holds_complex : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion, rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_holds_real : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion, rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion, rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.conditions rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.body rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.result rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H6, H7⟩ := hF
  have hr1 : c + d * x ^ 4 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 3 (f := fun y => c + d * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : (a + b * x ^ 4) * I.root (c + d * x ^ 4) 2 ≠ 0 := by
    rw [show (a + b * x ^ 4) * I.root (c + d * x ^ 4) 2 = I.root (c + d * x ^ 4) 2 * (a + b
        * x ^ 4) by ring]
    exact mul_ne_zero ((L.root_ne_zero H6 hr1)) (H7)
  refine ⟨⟨⟨H6, (L.root_ne_zero H6 hr1)⟩, H6, hn2⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H6 hr1)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 4) 2 = X1 at *
  obtain rfl : c = -(d * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion_holds_real : rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion_holds_complex : rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule054XSquaredTimesSqrtQuarticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

