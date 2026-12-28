module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule015TwoLinearsTimesQuadraticPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Quadratic recurrences with their written denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:15"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hc, hp⟩, hd⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(2 * a * c * (e * f + d * g) + -(b * (c * d * f + a * e * g))))
      (b ^ 2 * e * g + -(b * c * (e * f + d * g)) + 2 * c * (c * d * f + -(a * e * g)))
      t)).const_mul (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul (-((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) *
      (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero hc hp) hd)
  generalize (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.body = rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.result = rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.integrals = rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals := by decide


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:16"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t)).mul (hasDerivAt_line (a * (e * f + d * g))
      (-(c * d * f + -(a * e * g))) t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (2 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.body = rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.result = rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReduction.integrals = rubi01_02_01_03Version4_16Rule016TwoLinearsTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by decide


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, ⟨hc, hp⟩, hL⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul ((g * (c * d + -(b * e)) + c * e * f) *
      (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (2 * c * d + -(b * e)))
    (mul_ne_zero (mul_ne_zero hc hp) hL)
  generalize (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 +
    k0 * (p + 1) * (2 * c * f + -(b * g)) * U * W * hX

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "a" then -1 else if v = "b" then 0 else if v = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:27"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, ⟨hc, hd⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).const_mul ((d * g + e * f) * (2 * c * d * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (d * g + e * f) + 2 * e * f * (p + 1)) * (2 * c * d * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd) hp)
  generalize (2 * c * d * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 + 2 * k0 * (p + 1) * f * U * W * hX

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "a" then -1 else if v = "b" then 0 else if v = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

end OSR.Rubi
