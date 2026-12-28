module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules110To114AndUnreleasedRule092AndVersion4_16Rules007To042
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Splitting the quartic with its written coefficient scales -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The coefficient balance gives the factorization without any discriminant test. -/
def rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales : CalculusRule := { rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate with
  id := "integration.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.conditions
      rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.body
      rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.result rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hD, hA⟩ := hF
  have eA (x : 𝕜) : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * hrel
  have hA' := hA.mono fun x h => mul_ne_zero_iff.1 (eA x ▸ K.ne_zero _ _ h)
  refine ⟨⟨hD.mono fun x h => add_comm q (k : 𝕜) ▸ K.defined_add_int k h,
    ⟨Or.inl hd, Or.inl he⟩, hA'.mono fun x h => K.int_defined _ k h.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [add_comm (k : 𝕜) q, K.pow_add_int _ _ _ hA'.self_of_nhds.1, eA t]
  simp only [K.pow_int, mul_zpow]
  ring

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales_holds_real : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.HoldsForAllExponents .real :=
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales_holds_complex : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithWrittenFactorScales_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
