module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #1: rewriting as the same integral. -/
theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.conditions
      rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.body rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.result
      rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_real : rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_complex : rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule002TwoBinomialPowersRewriting.conditions rubi01_01_03_03Rule002TwoBinomialPowersRewriting.body rubi01_01_03_03Rule002TwoBinomialPowersRewriting.result rubi01_01_03_03Rule002TwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule002TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hcs
  obtain ⟨⟨hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (n * (k + l)) ∧
      P.pow x (n * (k + l)) = P.pow x n ^ k * P.pow x n ^ l := fun x h => by
    have := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A k l 0 (n * (k + l)) h h (by push_cast; ring)
    simpa using this
  refine ⟨⟨⟨hN.mono fun x h => (he x h).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, hN.mono fun x h => (hn x h).1,
    (hN.and hD).mono fun x h => (hf c d x l h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have h1 := hN.self_of_nhds
  rw [(he t h1).2, (hf a b t k h1 hB.self_of_nhds).2, (hf c d t l h1 hD.self_of_nhds).2]
  ring

theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_real : rubi01_01_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_complex : rubi01_01_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.conditions rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.body
      rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.result rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.integrals rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule003TwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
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
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_real : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_complex : rubi01_01_03_03Rule003TwoBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule003TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
