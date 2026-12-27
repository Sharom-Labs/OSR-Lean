module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRules001To004
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.body
      rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨2⁻¹, 2 * t, ?_⟩
  simp [rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain ⟨⟨hm, hq⟩, hp⟩ := hF
  have hk := (I.toInt?_eq _ _).1 hk
  have ht := K.ne_zero _ _ hm.self_of_nhds
  have hm' : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; rw [← hk]; field_simp; ring
  refine ⟨by simpa using hasStrictDerivAt_pow 2 t, ht, ⟨⟨?_, hq⟩, hp⟩, ?_⟩
  · filter_upwards [hm] with v hv
    rw [hk]
    exact K.int_defined _ _ (pow_ne_zero 2 (K.ne_zero _ _ hv))
  · rw [hk, hm', K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul]
    norm_cast
    field_simp

theorem rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_11Rule001XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end

end OSR.Rubi
