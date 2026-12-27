module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq_some_iff _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.body
      rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.integrals
      rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N) + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N) + c * x ^ (-(2 * N))) t⁻¹ :=
      (((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a).add
        ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c)
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H8) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2) (2 * k1 + k2) 0 H8 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H8))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X1 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, ⟨hp3.1, hp4.1⟩, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H8))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule002TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule002TwoBinomialPowersRewriting.body rubi01_02_03_03Rule002TwoBinomialPowersRewriting.result rubi01_02_03_03Rule002TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule002TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H7) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2) (2 * k1 + k2) 0 H7 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2
        * c + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H7))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + a)
          * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, hp4.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H7))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (X1 ^ 2 * c + a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
