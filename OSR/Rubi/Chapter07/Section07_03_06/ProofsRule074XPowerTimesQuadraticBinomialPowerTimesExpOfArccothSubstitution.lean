module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 7.3.6, rule 74: the substitution `y = arctanh(1/(a x))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem Section07_03_06.half_sub_inv_mul_self {F : Type} [Field F] {z : F} (h : z ≠ 0) : (z - z⁻¹) * 2⁻¹ * z = (z ^ 2 - 1) * 2⁻¹ := by
  rw [mul_right_comm, sub_mul, inv_mul_cancel₀ h, sq]

private theorem Section07_03_06.half_add_inv_mul_self {F : Type} [Field F] {z : F} (h : z ≠ 0) : (z + z⁻¹) * 2⁻¹ * z = (z ^ 2 + 1) * 2⁻¹ := by
  rw [mul_right_comm, add_mul, inv_mul_cancel₀ h, sq]

/-- `coth(arctanh(1/s)) = s`. -/
theorem Section07_03_06.coth_arctanh_inv (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) (A : TrigAndExpLaws I) {s : 𝕜} (s0 : s ≠ 0)
    (h : I.fnDefined .arctanh s⁻¹) : I.fnDefined .coth (I.fn .arctanh s⁻¹) ∧ I.fn .coth (I.fn .arctanh s⁻¹) = s := by
  have L := F.toInterpretationLaws
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J h
  have hB := L.pow.ne_zero _ _ (C.right 1)
  have hA := L.pow.ne_zero _ _ (C.left 1)
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have e : I.exp (I.fn .arctanh s⁻¹) ^ 2 = (1 + s⁻¹) * (1 + -s⁻¹)⁻¹ := by
    have h1 := X 2
    have p1 : ∀ z, P.pow z 1 = z := fun z => by simpa using L.pow.pow_int z 1
    rw [mul_inv_cancel₀ two, p1, p1, two_mul, A.exp_add] at h1
    rw [sq, h1]
  have e0 := A.exp_ne (I.fn .arctanh s⁻¹)
  have eS : I.fn .sinh (I.fn .arctanh s⁻¹) * I.exp (I.fn .arctanh s⁻¹) = s⁻¹ * (1 + -s⁻¹)⁻¹ := by
    rw [A.sinh_exp, half_sub_inv_mul_self e0, e]
    linear_combination 2⁻¹ * mul_inv_cancel₀ hB + s⁻¹ * (1 + -s⁻¹)⁻¹ * mul_inv_cancel₀ two
  have eC : I.fn .cosh (I.fn .arctanh s⁻¹) * I.exp (I.fn .arctanh s⁻¹) = (1 + -s⁻¹)⁻¹ := by
    rw [A.cosh_exp, half_add_inv_mul_self e0, e]
    linear_combination -2⁻¹ * mul_inv_cancel₀ hB + (1 + -s⁻¹)⁻¹ * mul_inv_cancel₀ two
  have s1 : I.fn .sinh (I.fn .arctanh s⁻¹) ≠ 0 := left_ne_zero_of_mul (eS ▸ mul_ne_zero (inv_ne_zero s0) (inv_ne_zero hB))
  refine ⟨A.coth_of _ s1, ?_⟩
  rw [A.coth_eq, ← div_eq_mul_inv, div_eq_iff s1]
  refine mul_right_cancel₀ e0 ?_
  rw [mul_assoc, eS, eC, ← mul_assoc, mul_inv_cancel₀ s0, one_mul]

private theorem Section07_03_06.arccoth_quadratic_substitution_integrand_eq {a c e s q t : 𝕜} (j k : ℤ) (a0 : a ≠ 0) (s0 : s ≠ 0) (q0 : q ≠ 0) (hs : s = a * t) :
    t ^ j * (-1 * c * (s ^ 2 * q)) ^ k * e = -1 * (-1 * c) ^ k * (a ^ (j + 1))⁻¹ *
      (e * s ^ (j + 2 * (k + 1)) * ((q⁻¹) ^ (k + 1))⁻¹ * (q⁻¹ * -(s⁻¹ ^ 2 * a))) := by
  have t0 : t ≠ 0 := right_ne_zero_of_mul (hs ▸ s0)
  have e1 : s ^ (j + 2 * (k + 1)) = a ^ j * t ^ j * ((s ^ 2) ^ k * s ^ 2) := by
    rw [zpow_add₀ s0, zpow_mul, hs, mul_zpow, ← hs, zpow_add_one₀ (by norm_cast; exact pow_ne_zero 2 s0)]
    norm_cast
  rw [e1, inv_zpow, inv_inv, zpow_add_one₀ q0, zpow_add_one₀ a0, mul_zpow, mul_zpow (s ^ 2)]
  have h1 := zpow_ne_zero j a0
  generalize (s ^ 2) ^ k = S
  generalize (-1 * c) ^ k = K
  field_simp

theorem rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) (A : TrigAndExpLaws I) (C : CoshOfArctanhLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_holds_of_integrand_values fun env hc => ⟨-1 * P.pow (-1 * env "c") (env "p") * (P.pow (env "a") (env "m" + 1))⁻¹,
    fun v => I.fn .arctanh (env "a" * v)⁻¹, fun v => ?_, fun t hF => ?_⟩
  · read_rule
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, ⟨j, hj⟩, k, hk⟩ := hc
  have a0 := left_ne_zero_of_mul w0
  have q0 : 1 - ((env "a" * t)⁻¹) ^ 2 ≠ 0 := C.arctanh_ne _ hs
  have eU : env "c" + env "d" * t ^ 2 = -1 * env "c" * ((env "a" * t) ^ 2 * (1 - ((env "a" * t)⁻¹) ^ 2)) := by
    rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ w0]
    linear_combination t ^ 2 * hd
  have u0 := L.pow.ne_zero _ _ hU
  rw [eU] at u0
  have c0 : -1 * env "c" ≠ 0 := left_ne_zero_of_mul u0
  obtain ⟨h1, h2⟩ := Section07_03_06.coth_arctanh_inv F J A w0 hs
  have h3 := C.cosh _ hs
  have h4 : I.fn .cosh (I.fn .arctanh (env "a" * t)⁻¹) ≠ 0 := fun h => by rw [h] at h3; simp at h3
  have h5 := eq_inv_of_mul_eq_one_left h3
  have dw : HasStrictDerivAt (fun v => (env "a" * v)⁻¹) (-(((env "a" * t)⁻¹) ^ 2 * env "a")) t := by
    refine ((hasStrictDerivAt_inv w0).comp t ((hasStrictDerivAt_id t).const_mul (env "a"))).congr_deriv ?_
    rw [inv_pow]
    ring
  have m1 : (j : 𝕜) + 1 = ((j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have m2 : (j : 𝕜) + ((2 * (k + 1) : ℤ) : 𝕜) = ((j + 2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  have m3 : (2 : 𝕜) * (k + 1) = ((2 * (k + 1) : ℤ) : 𝕜) := by push_cast; rfl
  refine ⟨_, ⟨w0, hs⟩, (C.hasStrictDerivAt_arctanh hs).comp t dw, mul_ne_zero (inv_ne_zero q0) (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero w0)) a0)), ?_, ?_, ?_⟩
  · simp only [hj, hk, h1, h2, m3, m2, L.pow.pow_int, L.pow.int_defined _ _ w0, L.pow.int_defined _ _ h4, A.cosh_def, zpow_ne_zero _ h4,
      or_true, ne_eq, not_false_eq_true, and_self, true_and]
  · simp only [hj, hk, h2, m1, m3, m2, L.pow.pow_int, eU]
    rw [zpow_mul (I.fn .cosh _), show I.fn .cosh (I.fn .arctanh (env "a" * t)⁻¹) ^ (2 : ℤ) = _ from by exact_mod_cast h5]
    exact Section07_03_06.arccoth_quadratic_substitution_integrand_eq j k a0 w0 q0 rfl
  · simp only [hj, hk, m1, L.pow.pow_int, L.pow.int_defined _ _ c0, L.pow.int_defined _ _ a0, zpow_ne_zero _ a0,
      or_true, ne_eq, not_false_eq_true, and_self, true_and]

theorem rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
    (CoshOfArctanhLaws.realWithHeads E)⟩

theorem rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)
    (TrigAndExpLaws.complexWithHeads E) (CoshOfArctanhLaws.complexWithHeads E)⟩

end OSR.Rubi
