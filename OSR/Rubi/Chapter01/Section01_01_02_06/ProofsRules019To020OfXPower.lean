module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule020XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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
    ¬rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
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

end OSR.Rubi
