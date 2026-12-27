module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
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

theorem rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution])).2.2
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
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0] at sourceW
    normalise [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,hq,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #70: rewriting as another integral. -/
theorem rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.conditions
      rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.result
      rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe h1 hp1
  generalize P.pow (a + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz5 : a + c * W4 = z5 at *
  field_simp

theorem rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule074XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #75: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body
      rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals
      rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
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
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N) + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N) + c * x ^ (-(2 * N))) t⁻¹ :=
      (((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a).add
        ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c)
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

theorem rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule075XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
