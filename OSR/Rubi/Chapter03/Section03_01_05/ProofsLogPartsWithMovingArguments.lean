module

public import OSR.Rubi.Chapter03.Section03_01_05.ProofsDenominatorConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm

/-! # Parts reductions for two moving logarithms -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem nonzero_log_scale {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ} {c n : String}
    (hc : c ≠ "x") (hn : n ≠ "x")
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (.app1 .ln (.app2 .mul (.var c) (.pow (.var "x") (.var n))))) : env c ≠ 0 := by
  intro h0
  simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hc, hn, h0] using h.self_of_nhds

/-- Only the written denominator and a moving-argument chart are used. -/
def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms : CalculusRule :=
  { rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions with
    id := "integration.rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"
    offCutComplex := rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.offCutComplex
    conditions := [.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "r") (.int 0)] }

/-- No custom heads are used. -/
def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.heads : List HeadSemantics := []

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms_holds_complex : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.HoldsForAllExponentsWithHeads rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.heads])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      have hc : env "c" ≠ 0 := nonzero_log_scale (by decide) (by decide) (hF _ (by decide) :
        ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ _ (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
      have hf : env "f" ≠ 0 := nonzero_log_scale (by decide) (by decide) (hF _ (by decide) :
        ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ _ (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms])
      have hr := ne_zero_of_conditionHoldsWithPowers hcs "r" (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms])
      rcases List.mem_pair.1 he with rfl | rfl
      · exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide))
      · exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hf hr (hF _ (by decide)))
    (fun E _ env hcs => (rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions_holds_of_laws _ _
      (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)) env
      (fun c hc => by
        have : c = .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0) := List.mem_singleton.1 hc
        subst c
        exact hcs _ List.mem_cons_self))

/-- Only the written denominator and a moving-argument chart are used. -/
def rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms : CalculusRule :=
  { rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions with
    id := "integration.rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"
    offCutComplex := rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.offCutComplex
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "r") (.int 0)] }

/-- No custom heads are used. -/
def rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.heads : List HeadSemantics := []

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms_holds_complex : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.HoldsForAllExponentsWithHeads rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.heads])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      have hc : env "c" ≠ 0 := nonzero_log_scale (by decide) (by decide) (hF _ (by decide) :
        ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ _ (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
      have hdiv := hcs _ (show .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0) ∈ rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.conditions from List.mem_cons_self)
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_ne_zero_iff] at hdiv
      have hn : env "n" ≠ 0 := hdiv.1.2
      have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms])
      have hm := ne_zero_of_conditionHoldsWithPowers hcs "m" (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms])
      have hr := ne_zero_of_conditionHoldsWithPowers hcs "r" (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms])
      rcases List.mem_pair.1 he with rfl | rfl
      · have hD := hF (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (by decide)
        have hd : env "d" ≠ 0 := by
          intro h0
          simpa [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
            FieldInterpretation.complex, h0] using hD.self_of_nhds
        have hxp := pow_defined_of_definedWithPowers (n := "m") (.var "x") (by decide) (hF _ (by decide))
        have hx' := (HasNonzeroDerivativeNear.var t).pow hm (by simpa [evalWithPowers] using hxp)
        have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined
            (env "e" + env "f" * x ^ env "m") (env "r") := by
          filter_upwards [hD] with x hx
          simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads] using hx.1.2.2
        exact (((hx'.const_mul hf).const_add (env "e")).pow hr hp |>.const_mul hd).congr fun v => by
          simp [evalWithPowers, PowerExtension.complexWithHeads]
      · exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    (fun E _ env hcs => (rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions_holds_of_laws _ _
      (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)) env
      (fun c hc => by
        have : c = .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0) := List.mem_singleton.1 hc
        subst c
        exact hcs _ List.mem_cons_self))

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.heads ∧
      (∀ c ∈ rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex partialFractionLogSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.varyingVariables (Function.update partialFractionLogSample "x" x) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, partialFractionLogSample]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hU : ∀ᶠ x : ℂ in 𝓝 1, 1 + Complex.log x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + Complex.log x) 1 from
        continuousAt_const.add (continuousAt_clog (by simp))) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hX, hU] with x hx hu
    norm_num [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionWithMovingLogarithms, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerateDenominatorConditions, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate,
      partialFractionLogSample, HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, PrincipalDomain.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, hx, hu, Complex.slitPlane_ne_zero hx]

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.heads ∧
      (∀ c ∈ rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex partialFractionLogSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.varyingVariables (Function.update partialFractionLogSample "x" x) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, partialFractionLogSample]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hU : ∀ᶠ x : ℂ in 𝓝 1, 1 + Complex.log x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + Complex.log x) 1 from
        continuousAt_const.add (continuousAt_clog (by simp))) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hU, hB] with x hx hu hb
    norm_num [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionWithMovingLogarithms, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerateDenominatorConditions, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate,
      partialFractionLogSample, HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, PrincipalDomain.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, hx, hu, Complex.slitPlane_ne_zero hx, hb, Complex.slitPlane_ne_zero hb]

end OSR.Rubi
