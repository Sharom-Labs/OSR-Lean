module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq_some_iff _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #76: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.body
      rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.result rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.integrals
      rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  have e4 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, e3, e4, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ (-(2 * N))) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (-(2 * N))
  have i3 := K.defined_intCast_nhds_of_ne_zero hi (M + 2)
  push_cast at i1 i2 i3
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i3, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_real : rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_complex : rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  exact ⟨⟨⟨H11, H12, H13⟩, ⟨H12, H15⟩, H16⟩, rfl⟩

theorem rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule096XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H10, H11, H12⟩, H13, H14⟩, rfl⟩

theorem rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule097XPowerTimesTwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a,
      env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m * P.pow x (-1
      * n) ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H14 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H10)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H14⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x (-1 * n) = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize P.pow (a + b * X2⁻¹ + c * (X2 ^ 2)⁻¹) p = X4 at *
  generalize (X2 * e + d) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule100XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
