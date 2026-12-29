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

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x^n)^p (c + d x^n)^q dx` for `n (p + q + 1) + 1 = 0`, over ℝ: `1 - z` is
`c (a + b x^n)/(a (c + d x^n))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The Gauss complement is positive whenever `c>0`, `b/a≥0`, and the source is defined. -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement : CalculusRule := { rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate with
  id := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.id ++ "OnPositiveGaussComplement"
  legacyId := rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.legacyId
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .gt (.var "n") (.int 0),
    .nint (.pow (.var "n") (.int (-1))),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n")),
    .gt (.var "c") (.int 0),
    .ge (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement.heads := rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement.heads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement.heads, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate.heads, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hn : 0 < n := by assumption
  have hi : ∀ k : ℤ, n⁻¹ ≠ k := by assumption
  have hb : ¬IsNonpositiveInteger n⁻¹ := not_isNonpositiveInteger_of_pos (by positivity)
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
  obtain ⟨M, dX, hM⟩ := exists_hasDerivAt_rpow_mul_eq (Q := fun _ => True) hn (.inr hX.self_of_nhds)
  have ha : a ≠ 0 := by assumption
  have hc : c ≠ 0 := by assumption
  have hcpos : 0 < c := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hslope : 0 ≤ b * a⁻¹ := by
    have h : 0 < b * a⁻¹ ∨ b = 0 ∨ a = 0 := by assumption
    exact (h.resolve_right fun h0 => h0.elim hb0 ha).le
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
    have hshift : 0 < 1 + (b * a⁻¹) * (v ^ n) := by linarith [mul_nonneg hslope hx]
    have hpos := mul_pos (mul_pos hcpos (inv_pos.2 h1)) hshift
    have h1z : 1 - (a * d + -(b * c)) * (v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) =
        c * (c + d * v ^ n)⁻¹ * (1 + (b * a⁻¹) * (v ^ n)) := by
      generalize v ^ n = X at *
      field_simp [h1.ne']
      ring
    linarith [h1z.symm ▸ hpos]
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


/-- The determinant is negative at this negative-integral-order instance. -/
theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 2 else if k = "p" then -1 else if k = "q" then -(1/2) else if k = "d" then 2 else 1
    (∀ c ∈ rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement.body := by
  norm_num [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormOnPositiveGaussComplement, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, intValue?_neg_one_real]
  intro j hj
  have h : (1 : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
  have hj' : (1 : ℤ) = 2 * j := by exact_mod_cast h
  omega

end
end OSR.Rubi
