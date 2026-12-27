module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules031To032OfThreeQuadraticBinomialPowersByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules031To032 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate with
  id := "integration.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:31"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.conditions rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.body
      rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.result rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_neg_one h
  refine ⟨⟨⟨⟨hAi, hCi⟩, hE⟩, ⟨hA, hCi⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  field_simp
  ring

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate with
  id := "integration.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:32"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.conditions rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.body
      rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.result rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb := hcs
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hA, hCi⟩, hE⟩, ⟨hAi, hC⟩, hE⟩, fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize hs : b * c + -(a * d) = s at *
  field_simp
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
