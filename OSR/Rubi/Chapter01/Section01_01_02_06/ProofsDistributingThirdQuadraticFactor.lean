module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRule014XPowerTimesThreeQuadraticBinomialPowersExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Distributing the third quadratic factor with arbitrary exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent : CalculusRule := { rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected with
  id := "integration.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:14"
  conditions := [] }

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.conditions rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.body
      rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 (left_ne_zero_of_mul hX0)), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (g ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    have hg := left_ne_zero_of_mul hX0
    field_simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent_holds_real : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate with
  id := "integration.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:14"
  conditions := [.ne (.var "e") (.int 0),
    .eq (.app2 .mul (.var "f") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "f") (.pow (.var "g") (.int 2)))] }

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.conditions rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.body
      rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.result rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hg⟩ := hcs
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hEi := hE.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨⟨hX, hA⟩, hC⟩, hEi⟩, ⟨⟨hX.mono fun x h => K.defined_add_two h, hA⟩, hC⟩, hEi⟩,
    fun Φ h1 h2 => ⟨Or.inl (pow_ne_zero 2 he), ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  have h3 : P.pow (e + f * t ^ 2) r = P.pow (e + f * t ^ 2) (r + -1) * (e + f * t ^ 2) := by
    rw [K.pow_add_neg_one r hE0]
    field_simp
  rw [K.pow_add_two m hX0, h3]
  have key : f * (e ^ 2)⁻¹ * (g * t) ^ 2 = f * t ^ 2 := by
    rcases hg with hg | rfl
    · rw [mul_pow, ← hg]
      field_simp
    · simp
  generalize P.pow (g * t) m = X
  linear_combination X * P.pow (a + b * t ^ 2) p * P.pow (c + d * t ^ 2) q *
    P.pow (e + f * t ^ 2) (r + -1) * key

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions_holds_real : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions_holds_complex : rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
