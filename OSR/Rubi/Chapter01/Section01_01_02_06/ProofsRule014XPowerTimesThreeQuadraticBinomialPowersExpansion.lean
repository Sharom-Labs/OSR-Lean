module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
