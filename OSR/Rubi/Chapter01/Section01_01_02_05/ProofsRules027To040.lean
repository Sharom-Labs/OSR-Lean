module

public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate", conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .gt (.var "q") (.int (0))] ++ [.ne (.var "b") (.int 0)]}

def rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate", conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .ge (.int (-1)) (.var "q")] ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]}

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

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux  : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "b" ≠ 0 := by
    have tmp := guards (rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  have pos : 0<env "q" := by
    have tmp := guards (rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq] at hs
  have vq := (intValue?_eq_some_iff _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr] at hs
  have vr := (intValue?_eq_some_iff _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(-1:ℝ))=some (jq+(-1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vq];push_cast;ring)
  have ppos : 0<jq := by exact_mod_cast (show (0:ℝ)<jq by rwa [←vq])
  constructor
  · intro j mem
    esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul (((env "d")*((env "b")⁻¹)))).add (h2.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))*((env "b")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq]
        rw [Toolkit.zpow_succ_eq_mul (env "a"+env "b"*t^2) jp (by grind)]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "c"+env "d"*t^2) jq ppos]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^(jq+ -1) = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        field_simp [nz]
        ring

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.Holds .real := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

/-- The third weight may vary with x; neither its derivative nor constancy is required.
The two leading weights may vary as well. Wherever they denote the p and q powers,
multiplying each by its own base implements the source's exponent shifts. -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_weighted_partial_fraction_identity {F : Type*} [Field F] (a b c d : F) (P Q W : F → F)
    (det : b*c-a*d ≠ 0) (x : F) :
    P x * Q x * W x =
      b / (b*c-a*d) * (P x * ((c+d*x^2)*Q x) * W x) -
      d / (b*c-a*d) * (((a+b*x^2)*P x) * Q x * W x) := by
  field_simp [det]
  ring

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux  : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have det : env "b"*env "c" + -(env "a"*env "d")≠0 := by
    have tmp := guards (rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  rcases hq : intValue? (env "q") with _|jq
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq] at hs
  have vq := (intValue?_eq_some_iff _ _).1 hq
  rcases hr : intValue? (env "r") with _|jr
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr] at hs
  have vr := (intValue?_eq_some_iff _ _).1 hr
  have sp : intValue? (env "p"+(1:ℝ))=some (jp+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vp];push_cast;ring)
  have sq : intValue? (env "q"+(1:ℝ))=some (jq+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vq];push_cast;ring)
  constructor
  · intro j mem
    esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq,assignmentWithIntegralValues,det]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "d")*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hp,hq,hr,sp,sq]
        rw [Toolkit.zpow_succ_eq_mul (env "a"+env "b"*t^2) jp (by grind)]
        rw [Toolkit.zpow_succ_eq_mul (env "c"+env "d"*t^2) jq (by grind)]
        generalize (env "a"+env "b"*t^2)^jp = Wp
        generalize (env "c"+env "d"*t^2)^jq = Wq
        generalize (env "e"+env "f"*t^2)^jr = Wr
        generalize eqD : env "b"*env "c" + -(env "a"*env "d")=Dval at det ⊢
        field_simp [det]
        subst Dval
        ring

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.Holds .real := rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux  : ¬ ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.conditions rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.body rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.result rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.integrals := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else (1:ℝ)
  let slope := fun hole:String=>eval FieldInterpretation.real (Function.update sample "x" (1:ℝ)) (if hole="I1" then rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.integrals[0].2 else rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.integrals[1].2)
  apply not_reductionHolds_of_result_undefined sample (1:ℝ) ?_ ?_ (fun hole v => slope hole*v) ?_ ?_
  · projectNum [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · intro j mem
    simp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion] at mem
    rcases mem with rfl|rfl <;> simpa [slope,rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion] using (hasDerivAt_id (1:ℝ)).const_mul _
  · projectNum [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Real.sqrt_eq_zero',assignmentWithIntegralValues]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_not_holds_real_integer_exponents : ¬rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion.Holds .real := rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05 with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)]
  priority := 9505
  description := "RUBI 1.1.3.5 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) ((rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := real_toInt?_neg_one
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := real_toInt?_two
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := real_toInt?_neg_two
  have h1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have h3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hpred : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by norm_num [h1]
  have hipred : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by norm_num [hm2]
  have rt (x : ℝ) : FieldInterpretation.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : FieldInterpretation.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have hc := hcs (rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions[0]!) (by simp [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate])
  norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Condition.Holds, Defined, eval, hm1, h2] at hc
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Defined, eval, h2, hm1, rt, rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, h2, hm1, h1, h3, hm2, hpred, hipred, rt, rd]
  all_goals try solve | grind -ring (splits := 4)
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t^2 by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t^2 by assumption)
  generalize Real.sqrt (env "c"+env "d"*t^2) = u at *
  generalize Real.sqrt (env "e"+env "f"*t^2) = v at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t^2 by linarith only [hC],
      show env "e" = v^2 - env "f"*t^2 by linarith only [hE]]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18011
  description := "RUBI 1.1.3.5 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#27"

/-- rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked) -/
def rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)]
  priority := 9092
  description := "rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#26"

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

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
    rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr] at h
  have hqle : env "q" ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
    rcases h with h | h
    · exact h.le
    · rw [h]
  have hq : q ≤ -1 := by
    rw [(intValue?_eq_some_iff _ _).1 hkq] at hqle
    exact_mod_cast hqle
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr, hq0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
    rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr] at h
  have hqle : (env "q").re ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    rcases h with h | h
    · exact h.2.le
    · rw [← h]; simp
  have hq : q ≤ -1 := by
    rw [(intValue?_eq_some_iff _ _).1 hkq] at hqle
    have : (q : ℝ) ≤ -1 := by simpa using hqle
    exact_mod_cast this
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr, hq0, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #26** with `(b c - a d)² ≠ 0` and `q < -1`: `b² (c + d x²)² - d (a + b x²) (2 b c - a d + b d x²) = (b c - a d)²`. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_q := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hk1 : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "q" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body →
      (k < 0 → (env "c" + env "d" * w ^ 2) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ 2) ≠ 0) ∧ (env "a" + env "b" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | exact hb0 | (intro h; apply hW; linear_combination (env "b" * env "c" + -1 * env "a" * env "d") * h)
  · simp only [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t ^ 2) ^ (k + 2) * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body = (env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹ := by
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result) =
        fun w => env "b" ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hC0 : (env "c" + env "d" * t ^ 2) ≠ 0 := ht.1 (by omega)
    have hZ : (env "c" + env "d" * t ^ 2) ^ (k + 2) = (env "c" + env "d" * t ^ 2) ^ k * (env "c" + env "d" * t ^ 2) ^ 2 := by
      rw [zpow_add₀ hC0]; norm_cast
    rw [hZ]
    have hA : (env "a" + env "b" * t ^ 2) * (env "a" + env "b" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "c" + env "d" * t ^ 2) ^ k = Z
    generalize (env "e" + env "f" * t ^ 2) ^ l = Y
    generalize (env "a" + env "b" * t ^ 2)⁻¹ = Ai at hA ⊢
    generalize ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = u at hu ⊢
    linear_combination (Z * Y) * (Ai * hu + (env "d" * u * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) * hA)

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .real :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .complex :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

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
/-- 1.1.2.5 #39: rewriting as the same integral. -/
theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule040ThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy _root_.OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.5 #31: raising the exponent of `a + b x^2` and lowering that of `c + d x^2`. -/
theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.body
      rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨hAi, hCi⟩, hE⟩, ⟨hA, hCi⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  field_simp
  ring

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.2.5 #32: raising one of the first two exponents. -/
theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.body
      rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hA, hCi⟩, hE⟩, ⟨hAi, hC⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize hs : b * c + -(a * d) = s at *
  field_simp
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_02_05.real_root_sq_and_hasDerivAt (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.real.root w 2) (1 / (2 * FieldInterpretation.real.root u 2)) u := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem Section01_01_02_05.complex_root_sq_and_hasDerivAt (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.complex.root w 2) (1 / (2 * FieldInterpretation.complex.root u 2)) u := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

omit [CharZero 𝕜] in
/-- #26: two division steps, raising the exponent of `c + d x^2`. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b ^ 2 * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-(d * ((b * c + -(a * d)) ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #27: one division step, raising the exponent of `c + d x^2`. -/
theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(d * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (b * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show q + 1 = q + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #29: raising the exponent of `a + b x^2` next to two square roots. -/
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hr⟩, hs⟩ := hcs
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ I.root (c + d * x ^ 2) 2 ≠ 0 ∧
      I.root (e + f * x ^ 2) 2 ≠ 0 := by
    filter_upwards [hD] with x h
    have h' : ((a + b * x ^ 2) ^ 2 ≠ 0 ∧ _) ∧ _ := h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
    exact ⟨fun h0 => h'.1.1 (by simp [h0]), h'.1.2, h'.2⟩
  obtain ⟨hA0, hR0, hQ0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hz.mono fun x h => Or.inl
    (And.intro (And.intro h.1 h.2.1) h.2.2)⟩,
    fun Φ h1 h2 => ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl
      (And.intro (And.intro (And.intro ha hr) hs) h.1)⟩, Or.inl ⟨⟨ha, hr⟩, hs⟩⟩, ?_⟩⟩
  have poly (a b : 𝕜) : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  obtain ⟨hR2, dR⟩ := root _ hR.self_of_nhds hR0
  obtain ⟨hQ2, dQ⟩ := root _ hQ.self_of_nhds hQ0
  have dR := dR.comp t (poly c d)
  have dQ := dQ.comp t (poly e f)
  have hRQ : I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2 = (c + d * t ^ 2) *
      (e + f * t ^ 2) * (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hR0 hQ0)]
    linear_combination I.root (e + f * t ^ 2) 2 ^ 2 * hR2 + (c + d * t ^ 2) * hQ2
  have dRQ : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2)
      ((d * t * (e + f * t ^ 2) + f * t * (c + d * t ^ 2)) *
        (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹) t := by
    convert dR.mul dQ using 1
    · rfl
    simp only [Function.comp_apply]
    generalize I.root (c + d * t ^ 2) 2 = R at *
    generalize I.root (e + f * t ^ 2) 2 = Q at *
    rw [← hR2, ← hQ2]
    field_simp
  have h := ((((hasDerivAt_id' t).mul dRQ).mul ((poly a b).inv hA0)).const_mul
    (b ^ 2 * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)).add
    ((h1.const_mul (-(d * f * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹))).add
    (h2.const_mul ((b ^ 2 * c * e + 3 * a ^ 2 * d * f + -(2 * a * b * (d * e + c * f))) *
      (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)))
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  simp only [Pi.mul_apply, Pi.inv_apply]
  simp only [mul_inv] at hRQ ⊢
  rw [hRQ]
  generalize (I.root (c + d * t ^ 2) 2)⁻¹ = R
  generalize (I.root (e + f * t ^ 2) 2)⁻¹ = Q
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hr' : b * c + -(a * d) = r at hr ⊢
  generalize hs' : b * e + -(a * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hr', ← hs']
  ring

theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_05.real_root_sq_and_hasDerivAt

theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_05.complex_root_sq_and_hasDerivAt

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.conditions rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.body rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.result rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn5 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn9 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))) (hn8)
  have hn10 : 2 * a * (a + b * x ^ 2) ≠ 0 := by
    rw [show 2 * a * (a + b * x ^ 2) = 2 * a * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn8)
  refine ⟨⟨⟨⟨H7, H8⟩, hn7⟩, ⟨H7, H8⟩, hn9⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hn10⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩, fun _ => hn3,
      fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hn11 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X2 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_real : rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_complex : rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.body rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.result rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) (H10)) (hn2)
  have hn5 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn5
          (by linear_combination 1 * h)
  have hn7 : a + b * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn7)) ((L.root_ne_zero H8 hn3))) (H10)
  have hn9 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn7)) (H10)
  have hn10 : 2 * f * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show 2 * f * I.root (c + d * x ^ 2) 2 = 2 * f * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) ((L.root_ne_zero H8 hn3))
  have hn11 := L.ne_zero_of_root_ne_zero H9 H10
  have hn12 : e + f * x ^ 2 ≠ 0 := fun h => hn11 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨Or.inr hp1.1, H9⟩, hn4⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn8⟩, H8, ⟨H7, H9⟩, hn9⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩,
      H8, hn10⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)⟩, ⟨fun _ => hn7, fun _ => hn12⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn7)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (e + f * x ^ 2) 2 = X3 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X3 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_05Rule036TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.body rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.result rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)
  have hn2 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 (L.root_pow _ _ H9 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn6)) (H10)) (hn2)
  have hn8 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn9 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn8
          (by linear_combination 1 * h)
  have hn10 : c + d * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hn11 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
      * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn6)) ((L.root_ne_zero H8 hn10))) (H10)
  have hn12 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn6)) ((L.root_ne_zero H8 hn10))
  refine ⟨⟨⟨H8, ⟨H7, Or.inr hp1.1⟩, hn7⟩, ⟨⟨⟨H7, H8⟩, H9⟩, hn11⟩, H9, ⟨H7, H8⟩, hn12⟩, ⟨⟨⟨⟨⟨⟨H7,
      H8⟩, H9, mul_ne_zero (by norm_num) (H10)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))⟩, ⟨fun _ => hn6, fun _ => hn10⟩,
      fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn10)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x ^ 2) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X3 ^ 2) + d * x ^ 2 = D2 at *
  generalize eD3 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_05Rule037TwoSqrtsOfQuadraticBinomialOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_complex : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_real : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.conditions rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.body rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.result rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2
      * (e + f * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2] at H10 ⊢
  have hr2 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9)))
  have hn2 : I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * (I.root (e + f * x ^ 2) 2 * (e + f
        * x ^ 2)) = I.root (a + b * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9)))) ((L.pow.ne_zero _ _ H9))
  refine ⟨⟨⟨H8, ⟨H7, hr1⟩, hn1⟩, H8, ⟨H7, Or.inr hp1.1⟩, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hr3 : c + d * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := c) (b := d) 1 (f := fun y => c + d * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hr3)
  have hx2 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx3 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx4 : e + f * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  generalize I.root (c + d * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(f * x ^ 2) + X1 ^ 2) + f * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_real : rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.HoldsForAllExponents .real := rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_complex : rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion.HoldsForAllExponents .complex := rubi01_01_02_05Rule038TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialToThreeHalvesExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
