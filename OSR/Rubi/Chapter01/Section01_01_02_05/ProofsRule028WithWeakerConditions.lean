module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rule028 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate with
  id := "integration.rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.conditions
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.body
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(d * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (b * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show q + 1 = q + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
