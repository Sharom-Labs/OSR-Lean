module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.Algebraic


@[expose] public section
noncomputable section

/-! # Recurrences for two powered quadratics at the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]


/-- Restrict the recurrence only at zeros of the written scalar divisors. -/
def rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06 with
  id := "integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)] }


theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.body
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, hpq⟩ := hcs
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero

  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Restrict the recurrence only at zeros of the written scalar divisors. -/
def rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction with
  id := "integration.rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:23"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)] }


theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.body
      rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.result rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, hpq⟩ := hcs
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero

  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul ((2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Restrict the recurrence only at zeros of the written scalar divisors. -/
def rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06 with
  id := "integration.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:24"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)] }


theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.body
      rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.result rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hf, hpq⟩ := hcs
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero

  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
