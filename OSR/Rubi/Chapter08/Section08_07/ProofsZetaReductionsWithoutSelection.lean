module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_07.ProofsRules001To005OfZetaAndLinearPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Weakened side conditions for special-function identities -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Z : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- The printed identity without its rule-selection tests. -/
def rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection : CalculusRule := { rubi08_07Rule003LinearPowerTimesZetaRewriting with
  id := "integration.rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection"
  conditions := [] }

noncomputable def rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.heads : List HeadSemantics := rubi08_07Rule003LinearPowerTimesZetaRewriting.heads

theorem rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection_holds_of_laws (zc : Section08_07.ZetaDerivativeLaws I Z D) (tc : Section08_07.TrigammaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.conditions rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.body rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.result rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.integrals := by
  intro env _ t hF
  simp [rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection, rubi08_07Rule003LinearPowerTimesZetaRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom] at hF ⊢
  have hD := hF.2.2.self_of_nhds
  rw [tc.head _ hD]
  exact ⟨⟨hF.1, hF.2.2.mono fun v hv => tc.dom _ hv⟩, fun Φ hΦ => hΦ⟩

theorem rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.heads rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection .real :=
  ⟨Section08_07.polyGamma_zeta_allHeadsHaveMeaning_real, fun _ hE => rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection_holds_of_laws (Section08_07.ZetaDerivativeLaws.real hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.real hE)⟩

theorem rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection.heads rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_polyGamma_zeta_complex, fun _ hE =>
    rubi08_07Rule003LinearPowerTimesZetaRewritingWithoutSelection_holds_of_laws (Section08_07.ZetaDerivativeLaws.complex hE (.tail _ (.head _))) (Section08_07.TrigammaDerivativeLaws.complex hE)⟩

/-- The printed identity without its rule-selection tests. -/
def rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions : CalculusRule := { rubi08_07Rule004LinearPowerTimesZetaReduction with
  id := "integration.rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions"
  conditions := [.ne (.var "s") (.int 2), .ne (.var "b") (.int 0)] }

noncomputable def rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_07Rule004LinearPowerTimesZetaReduction.heads

theorem rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (zc : Section08_07.ZetaDerivativeLaws I Z D) :
    ReductionHoldsForAllExponents I P "x" rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.conditions rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.body rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.result rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions, rubi08_07Rule004LinearPowerTimesZetaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, zc.head, zc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have h0 : s + -1 ≠ 0 := fun h => hF.2.1 (by linear_combination h)
  have h1 : s + -1 ≠ 1 := fun h => hcs.1 (by linear_combination h)
  have hb : b ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((Section08_07.hasDerivAt_pow_linear K hF.1.self_of_nhds).fun_mul
    (zc.comp h0 h1 hF.2.2.self_of_nhds)).mul_const (-(b * (s + -1))⁻¹)).fun_add
      (hΦ.const_mul (d * m * (b * (s + -1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [neg_add_cancel_right, sub_eq_add_neg m]
  field_simp
  ring

theorem rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.heads rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions .real :=
  ⟨Section08_07.allHeadsHaveMeaning_real, fun E hE => rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_07.ZetaDerivativeLaws.real hE (.head _))⟩

theorem rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions.heads rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_07.allHeadsHaveMeaning_complex, fun E hE =>
    rubi08_07Rule004LinearPowerTimesZetaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_07.ZetaDerivativeLaws.complex hE (.head _))⟩

end OSR.Rubi
