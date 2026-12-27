module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Rubi.Chapter08.Section08_06.StatedRules010To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Weakened side conditions for special-function identities -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- The printed identity without its rule-selection tests. -/
def rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions : CalculusRule := { rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction with
  id := "integration.rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.var "d") (.int 0), .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))] }

noncomputable def rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads : List HeadSemantics := rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads

theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (gc :
    Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG) :
    rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hab : env "a" ≠ 0 ∨ env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))) (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions])
    by_cases hb : env "b" = 0
    · have ha := hab.resolve_right (not_not.mpr hb)
      simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction, DefinedWithPowers, evalWithPowers, hb, ha]
    · simpa [rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction, DefinedWithPowers, evalWithPowers] using
        eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hG : ∀ᶠ x in 𝓝 t, a + b * x ∈ DG n := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (n + -1) :=
    (hG.and hz).mono fun x h => (gp.deriv _ _ h.1 h.2).1
  have h2 : ∀ᶠ x in 𝓝 t, ¬I.exp (a + b * x) = 0 ∨ P.powDefined (I.exp (a + b * x)) (-1) :=
    .of_forall fun x => .inl (C.exp_ne _)
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (gp.deriv _ _ hG.self_of_nhds hz.self_of_nhds).2.comp t
    (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_succ_eq_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * d⁻¹)))).congr_deriv ?_
  simp only [Function.comp, C.exp_neg]
  have h6 := C.exp_ne (a + b * t)
  field_simp
  ring

theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E)⟩

theorem rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads, Heads.incompleteGamma],
    fun E hE => rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_06Rule010LinearPowerTimesIncompleteGammaReductionWithDenominatorConditions.heads, rubi08_06Rule010LinearPowerTimesIncompleteGammaReduction.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E)⟩

end OSR.Rubi
