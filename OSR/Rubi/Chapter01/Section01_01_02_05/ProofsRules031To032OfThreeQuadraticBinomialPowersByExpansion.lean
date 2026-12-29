module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsProportionalBinomials -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticBinomialReductionCopies
import OSR.Toolkit.Syntax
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

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_off_all_cuts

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

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_complex : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_real : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real_integer_exponents
