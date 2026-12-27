module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.1 #8: splitting into two integrals. -/
theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.conditions
      rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.body rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.result
      rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have hba := hF
  obtain ⟨he1, -⟩ := hcs
  have hv1 : C = -(A + (-B)) := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize P.pow (a + b * I.sin (e + f * t)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion_holds_real : rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion_holds_complex : rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule008PowerOfLinearInSinTimesQuadraticInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.4.1 #9: splitting into two integrals. -/
theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.conditions
      rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.body rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.result
      rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  have hba := hF
  obtain ⟨he1, -⟩ := hcs
  have hv1 : C = -A := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize P.pow (a + b * I.sin (e + f * t)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion_holds_real : rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion_holds_complex : rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule009PowerOfLinearInSinTimesQuadraticBinomialInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
