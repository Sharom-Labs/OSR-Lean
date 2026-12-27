module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.5 #41: splitting into two integrals. -/
theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.conditions
      rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.body rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.result
      rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x + f * x ^ 2 = 0 ∨ P.powDefined (d + e * x + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : c ^ 2 * d ^ 2 + -(b * c * d * e) + a * c * e ^ 2 + b ^ 2 * d * f +
    -(2 * a * c * d * f) + -(a * b * e * f) + a ^ 2 * f ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz3
  grind

theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_real : rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_complex : rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #42: splitting into two integrals. -/
theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.conditions
      rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.body rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.result
      rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + f * x ^ 2 = 0 ∨ P.powDefined (d + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -(2 * a * c * d * f) + a ^ 2 * f ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_complex : rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
