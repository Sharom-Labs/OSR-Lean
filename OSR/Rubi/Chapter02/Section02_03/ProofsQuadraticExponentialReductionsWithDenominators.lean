module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Toolkit.ExponentialBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Affine powers times exponentials of quadratics, without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed reduction with its denominators and, for the two-term form, aligned coefficients. -/
def rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction with
  id := "integration.rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions"
  conditions := [.ne (.var "c") (.int 0), .ne (.app1 .ln (.var "F")) (.int 0)] }

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.conditions rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.body
      rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.result rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions, rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -mul_inv_rev, -neg_mul, -mul_neg] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "m" = m at *
  obtain ⟨hp, hE⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((hasDerivAt_const_add_const_mul_id a b t).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul c)).congr_deriv ?_
    simp; ring
  have hG := B.hasDerivAt_pow_comp C hq hE
  obtain ⟨hc, ⟨hl, hln⟩⟩ := hcs
  have hc2 := mul_ne_zero (two_ne_zero : (2 : 𝕜) ≠ 0) hc
  have hden := mul_ne_zero hc2 hln
  have hp1 := hp.mono fun _ h => K.defined_add_neg_one h
  simp only [show (-1 : 𝕜) * 2 = -2 by ring] at *
  have hp2 : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + -2) := by
    simpa using eventually_pow_defined_of_int_shift K (-2) hp (by push_cast; rfl)
  have he1 := K.pow_add_neg_one m hu
  have he2 : P.pow (d + e * t) (m + -2) = P.pow (d + e * t) m * ((d + e * t) ^ 2)⁻¹ := by
    simpa using K.pow_add_int (d + e * t) m (-2) hu
  have hP := K.hasDerivAt_affine_pow_div hp1.self_of_nhds
  refine ⟨by tauto, fun Φ H1 H2 => ⟨by tauto, ?_⟩⟩
  convert (((((hP.const_mul e).fun_mul hG).mul_const ((2 * c * I.ln F)⁻¹)).fun_add
    (H1.const_mul (-(b * e + -(2 * c * d)) * (2 * c)⁻¹))).fun_add
    (H2.const_mul (-(m + -1) * e ^ 2 * (2 * c * I.ln F)⁻¹))).congr_deriv ?_ using 1
  · funext v; ring
  simp only [he1, he2, div_eq_mul_inv]
  field_simp
  ring

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_real : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws PowerDerivativeLaws.real (.real .none) TrigAndExpLaws.real

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_complex : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  rubi02_03Rule048LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws PowerDerivativeLaws.complex (.complex .none) TrigAndExpLaws.complex


/-- The printed reduction with its denominators and, for the two-term form, aligned coefficients. -/
def rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction with
  id := "integration.rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions"
  conditions := [.ne (.var "e") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.conditions rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.body
      rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.result rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions, rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -mul_inv_rev, -neg_mul, -mul_neg] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "m" = m at *
  obtain ⟨hp, hE⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((hasDerivAt_const_add_const_mul_id a b t).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul c)).congr_deriv ?_
    simp; ring
  have hG := B.hasDerivAt_pow_comp C hq hE
  obtain ⟨he, hm, hl⟩ := hcs
  have hden := mul_ne_zero he hm
  have hden2 := mul_ne_zero (pow_ne_zero 2 he) hm
  have hp1 := hp.mono fun _ h => K.defined_add_one h
  have hp2 : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + 2) := by
    simpa using eventually_pow_defined_of_int_shift K 2 hp (by push_cast; rfl)
  have he1 := K.pow_add_one m hu
  have he2 : P.pow (d + e * t) (m + 2) = P.pow (d + e * t) m * (d + e * t) ^ 2 := by
    simpa using K.pow_add_int (d + e * t) m 2 hu
  obtain ⟨_, hP⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine ⟨by tauto, fun Φ H1 H2 => ⟨by tauto, ?_⟩⟩
  convert (((((hP.fun_mul hG).mul_const ((e * (m + 1))⁻¹)).fun_add
    (H1.const_mul (-(b * e + -(2 * c * d)) * I.ln F * (e ^ 2 * (m + 1))⁻¹))).fun_add
    (H2.const_mul (-(2 * c) * I.ln F * (e ^ 2 * (m + 1))⁻¹)))).congr_deriv ?_ using 1
  · funext v; ring
  simp only [he1, he2]
  field_simp
  ring

def rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.heads rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.heads rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_03Rule049LinearPowerTimesExpOfQuadraticReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

end OSR.Rubi
