module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Real primitive with a cube root of a cubic binomial. -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Normalize the cubic substitution using `B / (B²)^(1/3)` for the nonzero
coefficient `B`, so no power is taken of a negative base. The logarithms
are continued with absolute values. -/
def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm with
  id := "integration.rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.int (-1))) (.app2 .add (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.app2 .add (.app2 .mul (.pow (.int 6) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 3))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))))))))))
  description := "Normalized cubic-binomial antiderivative with real logarithms of absolute values" }

def rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = c = d = 1`, `b = 2`, at `x = 0`. -/
theorem rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.body rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedFormAbsoluteValueForm, rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, (show ∀ u v : ℝ, (FieldInterpretation.real.withHeadInterpretation E).lt u v ↔ u < v from fun _ _ => Iff.rfl), lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨det0, a0, _, c0, _⟩ := hc
  have KBase0 : (b * c - a * d) * c⁻¹ ≠ 0 := by
    apply mul_ne_zero _ (inv_ne_zero c0)
    simpa only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul] using det0
  simp only [neg_one_mul, neg_mul, show -(1 * (a * d)) = -(a * d) by rw [one_mul], ← sub_eq_add_neg] at ⊢
  generalize eB : (b * c - a * d) * c⁻¹ = B at *
  have BC : B * c = b * c - a * d := by rw [← eB, mul_assoc, inv_mul_cancel₀ c0, mul_one]
  have B0 : B ≠ 0 := KBase0
  have B2 : 0 < B ^ 2 := sq_pos_of_ne_zero B0
  obtain ⟨A3, _, _, A0, _⟩ := rpow_thirds B2
  let A := (B ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have k0' : B * A⁻¹ ≠ 0 := mul_ne_zero B0 (inv_ne_zero A0.ne')
  have hA : A ^ 3 = B ^ 2 := A3
  have k3' : (B * A⁻¹) ^ 3 = B := by
    rw [mul_pow, inv_pow, hA]
    field_simp [B0]
  generalize (B * ((B ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹) = k at *
  have k0 : k ≠ 0 := k0'
  have k3 : k ^ 3 = B := k3'
  have kc : k ^ 3 * c = b * c - a * d := by rw [k3, BC]
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  have factor (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) :
      c * (W v ^ 3 - k ^ 3 * v ^ 3) = a * (c + d * v ^ 3) := by
    linear_combination c * hw - v ^ 3 * kc
  have rad (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) (hv : c + d * v ^ 3 ≠ 0) :
      W v ^ 3 - k ^ 3 * v ^ 3 ≠ 0 := by
    intro z
    apply mul_ne_zero a0 hv
    rw [← factor v hw, z, mul_zero]
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 3) (hJ : c + d * v ^ 3 ≠ 0) :=
    let H := hasDerivAt_cubic_cube_root hQ
    cubic_binomial_substitution_slopes (W := W) (x := v) H.2.1 H.2.2
      (by change W v ^ 2 * (b * v ^ 2 / W v ^ 2) = _; field_simp [show W v ≠ 0 from H.1.ne'])
      H.1.ne' (rad v H.2.1 hJ)
  have H := hasDerivAt_cubic_cube_root htQ
  have hS := slopes t htQ htJ
  refine ⟨_, _, hS.2.2.1.const_mul (c * k)⁻¹, ?_, ?_⟩
  · change 1 * (W t * (c + d * t ^ 3))⁻¹ =
      (c * k)⁻¹ * (k * a / (W t * (W t ^ 3 - k ^ 3 * t ^ 3)))
    rw [one_mul]
    have w0 : W t ≠ 0 := H.1.ne'
    have z0 := rad t H.2.1 htJ
    have e := factor t H.2.1
    generalize W t ^ 3 - k ^ 3 * t ^ 3 = z at z0 e ⊢
    generalize c + d * t ^ 3 = J at htJ e ⊢
    field_simp [w0, htJ, z0, k0, c0]
    linear_combination e
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have S := slopes v hQ hJ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (first | simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.1 |
                 simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, W]

end OSR.Rubi
