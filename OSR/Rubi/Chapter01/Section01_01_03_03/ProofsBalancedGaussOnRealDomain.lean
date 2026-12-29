module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules008To009
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Balanced two-binomial Gauss primitives over the real power domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

private theorem real_power_derivative_times_base {E : HeadInterpretation ℝ} {n t : ℝ}
    (h : (PowerExtension.realWithHeads E).powDefined t n) :
    ∃ M, HasDerivAt (fun v : ℝ => v ^ n) M t ∧ t * M = n * t ^ n := by
  let K := PowerDerivativeLaws.realWithHeads E
  refine ⟨_, K.hasDerivAt_pow_div h, ?_⟩
  change t * (n * t ^ n / t) = n * t ^ n
  field_simp [K.ne_zero _ _ h]

/-- Restrict the real Gauss primitive by its scalar and branch domains. -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain : CalculusRule :=
  { rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:6"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
      .int (.var "p"),
      .ne (.var "a") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .nint (.pow (.var "n") (.int (-1))),
      .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n")),
      .ge (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain.heads : List HeadSemantics := rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain.heads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain.heads, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnRealGaussDomain, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hn : n ≠ 0 := by assumption
  have hi : ∀ k : ℤ, n⁻¹ ≠ k := by assumption
  have hb : ¬IsNonpositiveInteger n⁻¹ := not_isNonpositiveInteger_of_not_int hi
  have hX : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined v n := by assumption
  obtain rfl : q = -(k : ℝ) - 1 - n⁻¹ := by
    field_simp; linarith
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v ^ n) (-(k : ℝ) - 1 - n⁻¹)).mono fun v h =>
        pos_of_pow_defined h (fun j h => hi (-j - k - 1) (by push_cast; linarith))
  have hX0 : ∀ᶠ v in 𝓝 t, 0 ≤ v ^ n := by
    have he : (∃ j : ℤ, n * 2⁻¹ = j) ∨ ∀ x : ℤ, n ≠ x := by assumption
    filter_upwards [hX] with v hv
    rcases he with ⟨j, hj⟩ | he
    · obtain rfl : n = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
      rw [Real.rpow_intCast, zpow_mul]
      exact zpow_nonneg (by positivity) _
    · exact Real.rpow_nonneg (pos_of_pow_defined hv he).le _
  obtain ⟨M, dX, hM⟩ := real_power_derivative_times_base hX.self_of_nhds
  have ha : a ≠ 0 := by assumption
  have hc : c ≠ 0 := by assumption
  have hκ : 0 ≤ (b * c + -(a * d)) * a⁻¹ := by
    have ht : 0 < (b * c + -(a * d)) * a⁻¹ ∨ b * c + -(a * d) = 0 ∨ a = 0 := by assumption
    rcases ht with h | h | h
    · exact h.le
    · simp [h]
    · simp [h]
  have d1 : (PowerExtension.realWithHeads E).powDefined a k := K.int_defined _ _ ha
  have d2 : (PowerExtension.realWithHeads E).powDefined c (k + 1) := by
    exact_mod_cast K.int_defined _ (k + 1) hc
  have e1 : c ^ ((k : ℝ) + 1) = c ^ k * c := by rw [Real.rpow_add_one hc, Real.rpow_intCast]
  have d3 : c ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hc) hc
  have h : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n ∧
      0 ≤ c + d * v ^ n ∧
      0 < (c + d * v ^ n) ^ n⁻¹ ∧
      (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) < 1 := by
    filter_upwards [hC, hX0] with v h1 hx
    refine ⟨h1, h1.le, Real.rpow_pos_of_pos h1 _, ?_⟩
    have h3 : 0 ≤ (b * c + -(a * d)) * a⁻¹ * (v ^ n * (c + d * v ^ n)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (n⁻¹) (-(k : ℝ)) (1 + n⁻¹) ((a * d + -(b *
      c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => v * ((c + d * v ^ n) ^ n⁻¹)⁻¹) ((n⁻¹) * (n * c * ((c + d * t ^ n) ^
      n⁻¹)⁻¹ * (c + d * t ^ n)⁻¹)) t := by
    refine ((hasDerivAt_id' t).fun_mul ((hasDerivAt_rpow n⁻¹ ((dX.const_mul d).const_add c) (by
        assumption)).fun_inv (ne_of_gt (by assumption)))).congr_deriv ?_
    generalize (c + d * t ^ n) ^ n⁻¹ = Y at *
    generalize eC : c + d * t ^ n = C at *
    field_simp
    rw [← eC]
    linear_combination (-d) * hM
  have dZ : HasDerivAt (fun v => (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹)) ((a * d +
      -(b * c)) * a⁻¹ * (c * M / (c + d * t ^ n) ^ 2)) t := by
    refine ((dX.const_mul _).fun_mul ((((dX.const_mul d).const_add c).fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := 1 + n⁻¹) (t := t)
    (z := fun v => (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹)) hb (by ring) hzt dY dZ
        (by
      generalize (c + d * t ^ n) ^ n⁻¹ = Y at *
      generalize eC : c + d * t ^ n = C at *
      field_simp
      linear_combination (a * d - b * c) * hM)
  refine ((main.const_mul (a ^ k * (c ^ k * c)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · rw [show 1 - (a * d + -(b * c)) * t ^ n * ((c + d * t ^ n)⁻¹ * a⁻¹) =
      c * (a + b * t ^ n) * ((c + d * t ^ n)⁻¹ * a⁻¹) by
        have hC0 := ne_of_gt (by assumption : 0 < c + d * t ^ n)
        generalize t ^ n = X at *
        generalize eC : c + d * X = C at *
        field_simp
        subst eC; ring,
      show (c + d * t ^ n) ^ (-(k : ℝ) - 1 - n⁻¹) =
        ((c + d * t ^ n) ^ k)⁻¹ * (c + d * t ^ n)⁻¹ * ((c + d * t ^ n) ^ n⁻¹)⁻¹ by
        rw [Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt (by assumption)),
          Real.rpow_neg (le_of_lt (by assumption)), Real.rpow_intCast]
        ring]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k ha
    have z2 := zpow_ne_zero k hc
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < c + d * t ^ n))
    generalize a ^ k = X₁, c ^ k = X₂, (c + d * t ^ n) ^ k = X₃ at *
    field_simp

/-- Restrict the real Gauss primitive by its scalar and branch domains. -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain : CalculusRule :=
  { rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:7"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .or (.nint (.pow (.var "n") (.int (-1)))) (.gt (.pow (.var "n") (.int (-1))) (.int 0)),
      .nint (.var "p"),
      .nint (.var "q"),
      .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain.heads : List HeadSemantics := rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain.heads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain.heads, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormOnRealGaussDomain, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q at *
  casesm* _ ∧ _
  have hp : ∀ k : ℤ, p ≠ k := by assumption
  have hq : ∀ k : ℤ, q ≠ k := by assumption
  have hκ : 0 < c * a⁻¹ := by assumption
  have hn : n ≠ 0 := by assumption
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hb : ¬IsNonpositiveInteger n⁻¹ := by
    have hOr : ((¬n = 0 ∨ (PowerExtension.realWithHeads E).powDefined n (-1)) ∧
        (∀ k : ℤ, n⁻¹ ≠ k)) ∨ ((¬n = 0 ∨ (PowerExtension.realWithHeads E).powDefined n (-1)) ∧ 0 < n) := by assumption
    exact hOr.elim (fun h => not_isNonpositiveInteger_of_not_int h.2)
      (fun h => not_isNonpositiveInteger_of_pos (inv_pos.mpr h.2))
  have hX : ∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined v n := by assumption
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v ^ n) p).mono fun v h => pos_of_pow_defined h hp
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ n := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v ^ n) q).mono fun v h => pos_of_pow_defined h hq
  obtain rfl : q = -(n⁻¹ + p) - 1 := by
    field_simp; linarith
  obtain ⟨M, dX, hM⟩ := real_power_derivative_times_base hX.self_of_nhds
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ n ∧
      0 < c + d * v ^ n ∧
      0 < c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) ∧
      (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = 1 - c * (a + b * v ^ n) * ((c + d * v
          ^ n)⁻¹ * a⁻¹) := by
    filter_upwards [hA, hC] with v h1 h2
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) =
        c * a⁻¹ * ((a + b * v ^ n) * (c + d * v ^ n)⁻¹) by ring]
      positivity
    · field_simp
      ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (n⁻¹) (-p) (1 + n⁻¹) ((a * d + -(b * c)) *
      v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.1
    have hv2 := hv.2.2.2
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.1
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹)) (c * a⁻¹ * (M * (b
      * c + -(a * d)) / (c + d * t ^ n) ^ 2)) t := by
    refine (((dX.const_mul b).const_add a |>.const_mul _).fun_mul ((((dX.const_mul d).const_add
        c).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have dY : HasDerivAt (fun v => v * (a + b * v ^ n) ^ p * ((c + d * v ^ n) ^ (n⁻¹ + p))⁻¹) ((n⁻¹) *
      (n * c * ((a + b * t ^ n) ^ p * ((c + d * t ^ n) ^ (n⁻¹ + p))⁻¹) * (c + d * t ^ n)⁻¹) + p *
      ((c * a⁻¹ * (M * (b * c + -(a * d)) / (c + d * t ^ n) ^ 2)) / (c * (a + b * t ^ n) * ((c + d *
      t ^ n)⁻¹ * a⁻¹))) * (t * (a + b * t ^ n) ^ p * ((c + d * t ^ n) ^ (n⁻¹ + p))⁻¹)) t := by
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_rpow p ((dX.const_mul b).const_add a) (by
        assumption))).fun_mul
      ((hasDerivAt_rpow (n⁻¹ + p) ((dX.const_mul d).const_add c) (by assumption)).fun_inv (ne_of_gt
          (Real.rpow_pos_of_pos (by assumption) _)))).congr_deriv ?_
    have hY := Real.rpow_pos_of_pos (by assumption : 0 < c + d * t ^ n) (n⁻¹ + p)
    generalize (a + b * t ^ n) ^ p = Z, (c + d * t ^ n) ^ (n⁻¹ + p) = Y at *
    generalize t ^ n = X at *
    generalize eA : a + b * X = A at *
    generalize eC : c + d * X = C at *
    rcases eq_or_ne t 0 with rfl | t0
    · obtain rfl : X = 0 := by
        rw [zero_mul] at hM; exact (mul_eq_zero.1 hM.symm).resolve_left hn
      field_simp
      subst eA eC; ring
    · obtain rfl : M = n * X / t := by field_simp; linarith
      field_simp
      subst eA eC; ring
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1_symm (p := p) (c := 1 + n⁻¹) (z := fun v => (a * d + -(b * c)) * v ^ n *
      ((c + d * v ^ n)⁻¹ * a⁻¹)) hb (by ring)
    (h.mono fun v hv => hv.2.2.2) hBt dB dY (by
      generalize (a + b * t ^ n) ^ p = Z, (c + d * t ^ n) ^ (n⁻¹ + p) = Y at *
      generalize t ^ n = X at *
      generalize eA : a + b * X = A at *
      generalize eC : c + d * X = C at *
      rcases eq_or_ne t 0 with rfl | t0
      · obtain rfl : X = 0 := by
          rw [zero_mul] at hM; exact (mul_eq_zero.1 hM.symm).resolve_left hn
        field_simp
        subst eA eC; ring
      · obtain rfl : M = n * X / t := by field_simp; linarith
        field_simp
        subst eA eC; ring)
  refine ((main.const_mul (c⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.1
    dsimp only
    ring
  · rw [rpow_eq_inv_rpow_mul_inv (by assumption : 0 < c + d * t ^ n) rfl]
    field_simp

end OSR.Rubi
