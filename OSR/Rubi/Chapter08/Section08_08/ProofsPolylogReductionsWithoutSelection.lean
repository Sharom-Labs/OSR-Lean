module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Weakened side conditions for special-function identities -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed identity without its rule-selection tests. -/
def rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection : CalculusRule := { rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion with
  id := "integration.rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection"
  conditions := [] }

noncomputable def rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.heads : List HeadSemantics := rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion.heads

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.conditions rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.body
      rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.result rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection, rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h at *
  refine ⟨by tauto, fun Φ hΦ hΨ => ?_⟩
  refine ((hΦ.const_mul g).fun_add (hΨ.const_mul h)).congr_deriv ?_
  ring

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.heads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)⟩

theorem rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection.heads rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule019LinearInLogOfLinearTimesPolylogOverXExpansionWithoutSelection_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)⟩

/-- The printed identity without its rule-selection tests. -/
def rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions : CalculusRule := { rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction with
  id := "integration.rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions"
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0), .ne (.var "F") (.int 1)] }

noncomputable def rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction.heads

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (lc : PolyLogDerivativeLaws I L D) (A : PowerAlgebraLaws I P)
    (B : BaseLogarithm I P) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.conditions rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.body
      rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.result rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions, rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hc, hb, hp0, hF1⟩ := hcs
  obtain ⟨hm, ⟨hE, hp⟩, hD⟩ := hF
  obtain ⟨hF0, hl⟩ := B hc hb hF1 hE
  have hu := K.ne_zero _ _ hm.self_of_nhds
  have hm' := hm.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds
  have H := (((K.hasDerivAt_affine_pow_div hm.self_of_nhds).fun_mul hL).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))).fun_add
    (hΦ.const_mul (-(f * m * ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹))))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one m hu]
  field_simp
  ring

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.heads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE)
    (PowerAlgebraLaws.real_with_heads E) (BaseLogarithm.realWithHeads E)⟩

theorem rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions.heads rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => rubi08_08Rule026LinearPowerTimesPolylogOfExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
    (PowerAlgebraLaws.complex_with_heads E) (BaseLogarithm.complexWithHeads E)⟩

end OSR.Rubi
