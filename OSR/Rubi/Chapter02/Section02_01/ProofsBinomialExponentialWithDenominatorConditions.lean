module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.ProofsRules002To015OfLinearPower
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section
noncomputable section

/-! # Reductions of powers of a binomial in an exponential -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The printed identity with only its nonzero coefficient divisors. -/
def rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions : CalculusRule := { rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate with
  id := "integration.rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.conditions
      rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.body rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.result
      rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions, rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨ha, hd, hm1⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩, hU⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun x hx =>
    K.defined_add_one hx, Or.inl ⟨⟨ha, hd⟩, hm1⟩⟩, Or.inl ha⟩, ?_⟩⟩
  have hU0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hU.self_of_nhds
  simp only [K.pow_neg_one] at hΦ ⊢
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 hΦ ⊢
  have hC0 := hC.self_of_nhds
  have hc0 : c + d * t ≠ 0 := K.ne_zero _ _ hC0
  have hP := K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0)
  refine ((hP.mul_const _).add ((hΦ.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions_holds_real : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions_holds_complex : rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule010LinearPowerOverBinomialInExpReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The printed identity with only its nonzero coefficient divisors. -/
def rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions : CalculusRule := { rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate with
  id := "integration.rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.conditions
      rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.body rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.result
      rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions, rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have ha : a ≠ 0 := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, ⟨hE1, hE2⟩, hU.mono fun x hx => K.defined_add_one hx⟩, ⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩,
    hU⟩, fun Φ h1 h2 => ⟨Or.inl ha, ?_⟩⟩
  have hU0 := K.ne_zero _ _ hU.self_of_nhds
  rw [K.pow_add_one _ hU0] at h1
  simp only [K.pow_neg_one]
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 h1 h2 ⊢
  refine ((h1.const_mul a⁻¹).add ((h2.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  field_simp
  ring

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions_holds_real : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions_holds_complex : rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
