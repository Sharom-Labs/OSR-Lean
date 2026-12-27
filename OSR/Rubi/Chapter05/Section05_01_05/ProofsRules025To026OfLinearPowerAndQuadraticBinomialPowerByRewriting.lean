module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules025To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule only reorders the factors of the integrand. -/
theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.conditions
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.body rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.result
      rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients_holds_real : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients_holds_complex : rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule025LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAnyCoefficients_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

/-- The rule only reorders the factors of the integrand. -/
theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.conditions
      rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.body rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.result
      rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients_holds_real : rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients_holds_complex : rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule026LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAnyCoefficients_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

end OSR.Rubi
