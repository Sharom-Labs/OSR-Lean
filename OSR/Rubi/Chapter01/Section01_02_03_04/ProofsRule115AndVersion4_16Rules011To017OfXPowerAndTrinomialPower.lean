module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at half
  have rel := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at rel
  have doubled := gs rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,Condition.Holds] at doubled
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn] at source
  rcases hnon2 : I.toInt? (env "non2") with _|jnon2
  · project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn,hnon2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  have vh := (I.toInt?_eq _ _).1 hnon2
  have de : jn=2*jnon2 := by
    exact_mod_cast (show (jn:K)=2*(jnon2:K) by rw [←vn,←vh,half];ring)
  project [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,hm,hp,hq,hn,hnon2,dbln,dn2] at source ⊢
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

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Release #115: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body
      rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "f" = f, env "m" = m, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2,
    env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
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
  ring

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int
    Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int
    Section01_02.complex_pow_mul_of_opposite_slopes

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _
  (List.mem_of_getElem? (i := 7) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    7) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by
    decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var
    rfl) (.pow_eq_sq_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, hq1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H17 ⊢
  have hn2 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hn3 : P.pow x n * c * e + b * e - c * d ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n * c
        * e + b * e - c * d) * ((P.pow x n
        * e + d) / e ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n * e + d) ^ k1 * (P.pow x n * c * e + b
      * e - c * d) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n
          * e + d) * (P.pow x n * c * e + b * e - c * d)
          * e ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * P.pow x n) ^ k1 = (P.pow x n * e + d) ^ k1 := by
    rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ]
  have hp3 := L.shift (v := d + e * P.pow x n) (e := q + (k1 : 𝕜)) (r := P.pow (d + e
      * P.pow x n) q * (P.pow x n * e + d) ^ k1) 1 k1 H14 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn4 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n = ((P.pow x n * c * e + b
        * e - c * d)) / (e ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn3) (pow_ne_zero _ H5)
  have hp4 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * c * e + b * e - c * d) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * P.pow x n = (P.pow x n * c * e + b
          * e - c * d) * e ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp; ring),
          mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H12, H13, hp3.1⟩, ⟨H4, H5, H13⟩, hp4.1⟩, ?_⟩
  ring

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Version4_16Rule017XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
