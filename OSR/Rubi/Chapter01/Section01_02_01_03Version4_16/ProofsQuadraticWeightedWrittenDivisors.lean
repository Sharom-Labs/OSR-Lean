module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPowers

@[expose] public section
noncomputable section

/-! # Quadratic recurrences with their written denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:34"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t)).mul (hasDerivAt_line (a * g) (-(c * f)) t)).mul
      (Toolkit.hasDerivAt_sq t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-(2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-(t ^ 2 * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReduction.body = rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReduction.result = rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReduction.integrals = rubi01_02_01_03Version4_16Rule034XSquaredTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by decide


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:59"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (a * g) (-(c * f)) t)).const_mul ((2 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk0 -
    k0 * U * W * (a + c * t ^ 2) * c * f * (2 * p + 3) * hDi

theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body = rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result = rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals = rubi01_02_01_03Version4_16Rule059LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by decide


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨ha, hc⟩, hp⟩, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_pow_add_one K (f := fun v => d + e * v) hD0 (hasDerivAt_line d e t)).mul
    (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (f * a * c * e + -(a * g * c * d)) (c * (c * d * f + a * e * g))
        t)).const_mul (-(2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp) hr)
  generalize (2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  linear_combination (-((f + g * t) * U * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body = rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result = rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals = rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by decide

end OSR.Rubi
