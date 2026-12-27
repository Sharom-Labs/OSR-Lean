module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.ProofsRules001To017
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegralFunctionsAffine

@[expose] public section
noncomputable section

/-! # Weakened side conditions for special-function identities -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {ψ : 𝕜 → 𝕜 → 𝕜} {Dₐ : 𝕜 → Set 𝕜}

/-- The printed identity without its rule-selection tests. -/
def rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions : CalculusRule := { rubi08_06Rule013LinearPowerTimesLogGammaReduction with
  id := "integration.rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads

theorem rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P) (pc : Section08_06.PolyGammaDerivativeLaws I ψ Dₐ) (lg : Section08_06.LogarithmGammaDerivativeLaws I ψ Dₐ) :
    ReductionHoldsForAllExponents I P "x" rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.conditions rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.body
      rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.result rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions, rubi08_06Rule013LinearPowerTimesLogGammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pc.head, pc.dom, lg.head,
    lg.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have hD : ∀ᶠ v in 𝓝 t, a + b * v ∈ Dₐ (-2) := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) m := by tauto
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  obtain ⟨-, hP⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := (pc.deriv _ _ hD.self_of_nhds).comp t (hasDerivAt_const_add_const_mul_id a b t)
  rw [show (-2 : 𝕜) + 1 = -1 by norm_num] at hG
  have H := ((hP.fun_mul hG).mul_const b⁻¹).fun_add (hΦ.const_mul (-d * m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp]; ring)
  simp only [Function.comp]
  have hb : b ≠ 0 := by tauto
  field_simp
  ring

theorem rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (.real (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE) (.real (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE)⟩

theorem rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads, Heads.logGamma, Heads.polyGamma], fun E hE =>
    rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (.complex (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE) (.complex (by simp [rubi08_06Rule013LinearPowerTimesLogGammaReductionWithDenominatorConditions.heads, rubi08_06Rule013LinearPowerTimesLogGammaReduction.heads]) hE)⟩

end OSR.Rubi
