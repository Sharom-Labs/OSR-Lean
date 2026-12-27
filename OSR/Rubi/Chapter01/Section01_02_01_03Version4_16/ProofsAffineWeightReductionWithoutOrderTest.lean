module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine factor divides the quadratic; the displayed coefficient denominators must be nonzero. -/
def rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection : CalculusRule := { rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:32"
  conditions := [
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.conditions
      rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.body rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.result
      rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hc, he, hn⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)).add
    (hΦ.const_mul ((m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * e * (m + 2 * p + 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * e * (m + 2 * p + 2))
    (mul_ne_zero (mul_ne_zero hc he) hn)
  generalize (c * e * (m + 2 * p + 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  have hk : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX +
    (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) * (2 * c * f + -(b * g))) * U * W * hk

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_holds_real : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_holds_complex : rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


/-- Both the affine factor and the quadratic have positive values at x = 1. -/
def affineWeightReductionSample : String → ℝ
  | "a" | "f" | "m" => 2
  | "b" => 3
  | _ => 1

theorem rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection_instance :
    (∀ c ∈ rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineWeightReductionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update affineWeightReductionSample "x" 1) rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineWeightReductionSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
      PowerExtension.real, Real.rpow_natCast, affineWeightReductionSample]
  · norm_num [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionWithoutSelection, rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, DefinedWithPowers, evalWithPowers, Expr.closed,
      PowerExtension.real, Real.rpow_natCast, affineWeightReductionSample, Function.update]
  · intro h
    have hm := h (.or (.ne (.var "m") (.int 2)) (.eq (.var "d") (.int 0))) (by simp [rubi01_02_01_03Version4_16Rule032LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, affineWeightReductionSample] at hm

end OSR.Rubi
