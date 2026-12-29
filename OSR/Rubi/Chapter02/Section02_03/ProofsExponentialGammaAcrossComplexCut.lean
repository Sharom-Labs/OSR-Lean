module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules014To099
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # An exponential of nested linear powers, with a positive integral upper gamma shape -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A positive integer gamma shape permits the written gamma argument on the cut. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut : CalculusRule :=
  { rubi02_03Rule099ExpOfLinearPowerClosedForm with
    id := "integration.rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut"
    offCutComplex := []
    conditions := .int (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1))) :: .gt (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1))) (.int 0) :: rubi02_03Rule099ExpOfLinearPowerClosedForm.conditions }

noncomputable def rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut.heads : List HeadSemantics := rubi02_03Rule099ExpOfLinearPowerClosedForm.heads

theorem rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut.heads
      rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut .complex := by
  refine holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["d"] (by decide)
    ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have B := ExponentialBaseLaws.complex E
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (show E.Admits HeadSemantics.complex [Heads.incompleteGamma] from hE)
  have gp := Section08_06.IncompleteGammaPowerLaws.complex E
  simp [rubi02_03Rule099ExpOfLinearPowerClosedFormWithIntegralGammaShapeAcrossComplexCut, rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨⟨_, k, hk⟩, ⟨_, hpos⟩, hb, hd, hm, hn, h1⟩ := hcs
  have h2 := hF.self_of_nhds.1
  have hX := Section02_03.isExponentialBase_nested_monomial B K A hb hd hm hn h2.1 h2.2 (hF.mono fun v h => h.2)
  have hshape : n⁻¹ * m⁻¹ = (k : ℂ) := I.toInt?_eq _ _ |>.1 hk
  have hkpos : (0 : ℂ).re < (k : ℂ).re := by
    rw [← hshape]
    exact hpos.2.2
  have hArg (v : ℂ) (hv : P.powDefined (c * P.pow (a + b * v) n) m) :
      P.powDefined (-(d * P.pow (c * P.pow (a + b * v) n) m * I.ln F)) (n⁻¹ * m⁻¹) ∧
        -(d * P.pow (c * P.pow (a + b * v) n) m * I.ln F) ∈ incompleteGammaDomain (n⁻¹ * m⁻¹) := by
    rw [hshape]
    exact ⟨.inr ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd (A.ne_zero _ _ hv)) (B.ln_ne _ hX.1 h1)), k, rfl⟩,
      mem_incompleteGammaDomain_of_pos_int k hkpos _⟩
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := hArg v h.1.2
    exact ⟨⟨⟨Or.inl ⟨hm, hn⟩, h.1, hX.1⟩, h3.2⟩, ⟨⟨h.1, hX.1⟩, Or.inl ⟨hm, hn⟩, h3.1⟩,
      Or.inl ⟨⟨⟨hb, hm⟩, hn⟩, A.ne_zero _ _ h3.1⟩⟩
  have hu := K.ne_zero _ _ h2.1
  have hV := A.ne_zero _ _ h2.2
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp (hasDerivAt_const_add_const_mul_id a b t) (Section02_03.hasDerivAt_scaled_linear_power_power K h2.1 h2.2)
    (by field_simp) (hArg t h2.2)
  refine ((H.const_mul (-(b * m * n)⁻¹)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hX.2 _).2, mul_comm (I.ln F)]
    field_simp
  · simp only [mul_inv]
    ring

end OSR.Rubi
