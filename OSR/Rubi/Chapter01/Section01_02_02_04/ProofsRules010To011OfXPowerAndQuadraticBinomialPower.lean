module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_succ_isInteger I env (guards (.int Toolkit.halfOfMPlusOne) (by simp [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Toolkit.halfOfMPlusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Release #10: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body
      rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' : (m + -1) * 2⁻¹ = ((k - 1 : ℤ) : 𝕜) := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    push_cast
    linear_combination (I.toInt?_eq _ _).1 hk - mul_inv_cancel₀ h2
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) (k - 1)
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * (k - 1) + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, ⟨k3, hi1⟩, Hg2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = 2 * (k3 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k3) = (x ^ k3) ^ 2 := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k3 : 𝕜)) (r := (x ^ k3) ^ 2) (2
      * k3) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz2 : (-1 : 𝕜) ^ (k3 - 1) = (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : d ^ (k3 - 1) = d ^ k3
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k3) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := 2 * (k3 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k3
      * (-1 : 𝕜)⁻¹ * (d ^ k3 * d⁻¹)) (k3 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow, hz2, hz3])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜)) (r := (a
      * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz4 : (d + e * x ^ 2) ^ (k2 + 1) = (d + e * x ^ 2) ^ k2 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H10) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k2
      * (d + e * x ^ 2)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz4)
  have hz5 : e ^ (2 * k1 + k3) = e ^ k3
      * (e ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k3) (n := k1) H4 1 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜) + 2 * (k3 : 𝕜) * 2⁻¹) (r := e ^ k3
      * (e ^ k1) ^ 2) (2 * k1 + k3) (H4)
      (by push_cast; ring) (hz5)
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * (e ^ k3 * (e ^ k1) ^ 2) * ((k2 : 𝕜) + 1) = 2 * e ^ k3 * ((k2 : 𝕜) + 1)
        * (e ^ k1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k3 H4))) (hn3))
        (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp6.1, (L.pow.ne_zero _ _ H10), ⟨⟨hp7.1, hp1.1⟩, hp3.1⟩, hp4.1, hp5.1⟩, ⟨⟨⟨⟨hp4.1,
      hp5.1⟩, hp6.1⟩, hp7.1, hn4⟩, hp7.1, hn4⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : e ^ k3 ≠ 0 := (zpow_ne_zero k3 H4)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize x ^ k3 = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k3 = X4 at *
  generalize d ^ k3 = X5 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X6 at *
  generalize e ^ k3 = X7 at *
  generalize e ^ k1 = X8 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
