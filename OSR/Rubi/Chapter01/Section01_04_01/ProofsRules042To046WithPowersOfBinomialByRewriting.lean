module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.body rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "a1"+env "b1"*z^jnon2)*(env "a2"+env "b2"*z^jnon2)=env "a1"*env "a2"+env "b1"*env "b2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "a1"+env "b1"*z^jnon2) (env "a2"+env "b2"*z^jnon2) jp
  rw [factor] at power
  have nonzero : jp<0 → env "a1"*env "a2"+env "b1"*env "b2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule046FourBinomialPowersRewriting.conditions rubi01_04_01Rule046FourBinomialPowersRewriting.body rubi01_04_01Rule046FourBinomialPowersRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_04_01Rule046FourBinomialPowersRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_04_01Rule046FourBinomialPowersRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_04_01Rule046FourBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hr,hp,hq,hn,hn2] at source ⊢
  have factor : (env "e1"+env "f1"*z^jn2)*(env "e2"+env "f2"*z^jn2)=env "e1"*env "e2"+env "f1"*env "f2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "e1"+env "f1"*z^jn2) (env "e2"+env "f2"*z^jn2) jr
  rw [factor] at power
  have nonzero : jr<0 → env "e1"*env "e2"+env "f1"*env "f2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule046FourBinomialPowersRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule046FourBinomialPowersRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule046FourBinomialPowersRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #42: `(a1 + b1 x^(n/2))^p (a2 + b2 x^(n/2))^p = (a1 a2 + b1 b2 x^n)^p` when `a2 b1 + a1 b2 =
  0`. -/
theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.body
      rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.result rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q, env "u" = u, env
    "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, hN, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_real : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_complex : rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting_holds_off_all_cuts

/-- #43: #42 next to a power of a trinomial. -/
theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q, env
    "u" = u, env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "non2" = non2, env
    "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨hH, hA⟩, -, hB⟩, ⟨hN, hN2⟩, hC⟩ := hF
  have h2n : 2 * non2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x non2) : a1 * a2 + b1 * b2 * P.pow x n =
      (a1 + b1 * P.pow x non2) * (a2 + b2 * P.pow x non2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x non2 * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x non2) p h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a1 * a2 + b1 * b2 * P.pow x n) p :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_off_all_cuts

/-- #46: #42 next to two powers of binomials. -/
theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule046FourBinomialPowersRewriting.conditions rubi01_04_01Rule046FourBinomialPowersRewriting.body
      rubi01_04_01Rule046FourBinomialPowersRewriting.result rubi01_04_01Rule046FourBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule046FourBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r, env "e1" = e1, env "f1" = f1, env "e2" = e2, env "f2" = f2, env "n2" = n2
    at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hh, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨⟨⟨hN, hP⟩, -, hC⟩, hH, hA⟩, -, hB⟩ := hF
  have h2n : 2 * n2 = n := by rw [hh]; field_simp
  have hs (x : 𝕜) (hx : P.powDefined x n2) : e1 * e2 + f1 * f2 * P.pow x n =
      (e1 + f1 * P.pow x n2) * (e2 + f2 * P.pow x n2) := by
    rw [← h2n, (Toolkit.pow_two_mul_eq_sq combine hx).2]
    linear_combination -P.pow x n2 * hrel
  have hp (x : 𝕜) := product e1 e2 f1 f2 (P.pow x n2) r h1 h2 hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x n) r :=
    (hH.and (hA.and hB)).mono fun x h => (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1
  refine ⟨by tauto, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hH.self_of_nhds, (hp t hA.self_of_nhds hB.self_of_nhds).2]
  ring

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_real : rubi01_04_01Rule046FourBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_04_01Rule046FourBinomialPowersRewriting_holds_complex : rubi01_04_01Rule046FourBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_01Rule046FourBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears

end

end OSR.Rubi
