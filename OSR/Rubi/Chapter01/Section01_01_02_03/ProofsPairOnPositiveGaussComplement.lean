module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x^2)^p (c + d x^2)^q dx` for `2 (p + q + 1) + 1 = 0`, over ℝ: `1 - z` is
`c (a + b x^2)/(a (c + d x^2))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The Gauss complement is positive whenever `c>0`, `b/a≥0`, and the source is defined. -/
def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement : CalculusRule := { rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate with
  id := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.id ++ "OnPositiveGaussComplement"
  legacyId := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate.legacyId
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .gt (.var "c") (.int 0),
    .ge (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement.heads := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate.heads

theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement.heads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement.heads, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate.heads, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  have hb : ¬IsNonpositiveInteger (2⁻¹ : ℝ) := not_isNonpositiveInteger_of_pos (by norm_num)
  obtain rfl : q = -(k : ℝ) - 1 - 2⁻¹ := by linarith
  have hC : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v ^ 2) (-(k : ℝ) - 1 - 2⁻¹)).mono fun v h =>
        pos_of_pow_defined h (fun j h => by
      have : ((2 * (j + k + 1) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega)
  have hX0 : ∀ᶠ v in 𝓝 t, 0 ≤ v ^ 2 := .of_forall fun v => sq_nonneg v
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
  have h : ∀ᶠ v in 𝓝 t, 0 < c + d * v ^ 2 ∧
      0 ≤ c + d * v ^ 2 ∧
      0 < √(c + d * v ^ 2) ∧
      (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹) < 1 := by
    filter_upwards [hC, hX0] with v h1 hx
    refine ⟨h1, h1.le, Real.sqrt_pos.2 h1, ?_⟩
    have hshift : 0 < 1 + (b * a⁻¹) * (v ^ 2) := by linarith [mul_nonneg hslope hx]
    have hpos := mul_pos (mul_pos hcpos (inv_pos.2 h1)) hshift
    have h1z : 1 - (a * d + -(b * c)) * (v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹) =
        c * (c + d * v ^ 2)⁻¹ * (1 + (b * a⁻¹) * (v ^ 2)) := by
      generalize v ^ 2 = X at *
      field_simp [h1.ne']
      ring
    linarith [h1z.symm ▸ hpos]
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (2⁻¹) (-(k : ℝ)) (3 * 2⁻¹) ((a * d + -(b *
      c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => v * (√(c + d * v ^ 2))⁻¹) ((2⁻¹) * (2 * c * (√(c + d * t ^ 2))⁻¹ *
      (c + d * t ^ 2)⁻¹)) t := by
    refine ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const_add_mul_sq_real.sqrt (ne_of_gt (by assumption))).fun_inv
        (ne_of_gt (by assumption)))).congr_deriv ?_
    have hY2 : √(c + d * t ^ 2) ^ 2 = c + d * t ^ 2 := Real.sq_sqrt (le_of_lt (by assumption))
    generalize √(c + d * t ^ 2) = Y at *
    rw [← hY2]
    field_simp
    linear_combination hY2
  have dZ : HasDerivAt (fun v => (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹)) ((a * d +
      -(b * c)) * a⁻¹ * (c * (2 * t) / (c + d * t ^ 2) ^ 2)) t := by
    refine (((hasDerivAt_pow 2 t |>.congr_deriv (by norm_num : _ = 2 * t)).const_mul _).fun_mul
        (((((hasDerivAt_pow 2 t |>.congr_deriv (by norm_num : _ = 2 * t)).const_mul d).const_add
        c).fun_inv (ne_of_gt (by assumption))).mul_const _)).congr_deriv ?_
    field_simp
    ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := 3 * 2⁻¹) (t := t)
    (z := fun v => (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹)) hb (by ring) hzt dY dZ
        (by
      generalize √(c + d * t ^ 2) = Y at *
      generalize eC : c + d * t ^ 2 = C at *
      field_simp)
  refine ((main.const_mul (a ^ k * (c ^ k * c)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · rw [show 1 - (a * d + -(b * c)) * t ^ 2 * ((c + d * t ^ 2)⁻¹ * a⁻¹) =
      c * (a + b * t ^ 2) * ((c + d * t ^ 2)⁻¹ * a⁻¹) by
        have hC0 := ne_of_gt (by assumption : 0 < c + d * t ^ 2)
        generalize t ^ 2 = X at *
        generalize eC : c + d * X = C at *
        field_simp
        subst eC; ring,
      show (c + d * t ^ 2) ^ (-(k : ℝ) - 1 - 2⁻¹) =
        ((c + d * t ^ 2) ^ k)⁻¹ * (c + d * t ^ 2)⁻¹ * (√(c + d * t ^ 2))⁻¹ by
        rw [Real.sqrt_eq_rpow, one_div, Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt
            (by assumption)),
          Real.rpow_neg (le_of_lt (by assumption)), Real.rpow_intCast]
        ring]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k ha
    have z2 := zpow_ne_zero k hc
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < c + d * t ^ 2))
    generalize a ^ k = X₁, c ^ k = X₂, (c + d * t ^ 2) ^ k = X₃ at *
    field_simp


/-- The determinant is negative at this negative-integral-order instance. -/
theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement_instance_real :
    let env : String → ℝ := fun k => if k = "p" then -1 else if k = "q" then -(1/2) else if k = "d" then 2 else 1
    (∀ c ∈ rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement.body := by
  norm_num [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnPositiveGaussComplement, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, intValue?_neg_one_real]


end
end OSR.Rubi
