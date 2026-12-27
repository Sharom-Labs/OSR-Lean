module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
  have factor : (env "d1"+env "e1"*z^jnon2)*(env "d2"+env "e2"*z^jnon2)=env "d1"*env "d2"+env "e1"*env "e2"*z^jn := by
    rw [de,zpow_two_mul_eq_sq]
    exact mul_linear_conjugates_of_cross_sum_zero _ _ _ _ _ rel
  have power := mul_zpow (env "d1"+env "e1"*z^jnon2) (env "d2"+env "e2"*z^jnon2) jq
  rw [factor] at power
  have nonzero : jq<0 → env "d1"*env "d2"+env "e1"*env "e2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Release #64: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have step (x : 𝕜) (hy : P.powDefined x (n * 2⁻¹)) (hu : P.powDefined
    (d1 + e1 * P.pow x (n * 2⁻¹)) q)
      (hv : P.powDefined (d2 + e2 * P.pow x (n * 2⁻¹)) q) :
      P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q ∧ P.pow (d1 * d2 + e1 * e2 * P.pow x n) q =
        P.pow (d1 + e1 * P.pow x (n * 2⁻¹)) q * P.pow (d2 + e2 * P.pow x (n * 2⁻¹)) q := by
    have h := (double_and_negative_power_values K combine hy).2.2.1
    rw [show 2 * (n * 2⁻¹) = n by field_simp] at h
    rw [h, show d1 * d2 + e1 * e2 * P.pow x (n * 2⁻¹) ^ 2 =
      (d1 + e1 * P.pow x (n * 2⁻¹)) * (d2 + e2 * P.pow x (n * 2⁻¹)) by
        linear_combination -P.pow x (n * 2⁻¹) * h0]
    by_cases hi : ∃ j : ℤ, q = j
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)),
        by simp only [K.pow_int, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? q = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact conjugate d1 e1 d2 e2 q _ (hd1.resolve_left hi') (hd2.resolve_left hi')
        (by linear_combination h0) hi hu hv
  have hW : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q := by
    filter_upwards [hY, hU, hV] with x h₁ h₂ h₃ using (step x h₁ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [(step t hY.self_of_nhds hU.self_of_nhds hV.self_of_nhds).2]

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int
    Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int
    Section01_02.complex_pow_mul_of_opposite_slopes

end

end OSR.Rubi
