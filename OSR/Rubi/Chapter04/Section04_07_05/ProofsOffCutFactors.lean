module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedOffCutFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerWeights
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Rubi section 4.7.5: factors of a power, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, hn.congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.body rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.result rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExtension.complexWithHeads E).powDefined (env "a" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "p") → (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.pow_eq_zpow_mul_weight_mul_pow (c := env "a") (p := 1) (q := env "p") (s := (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])) (B := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) hj (by rw [L.pow.pow_one]) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := fun v => env "a" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (B := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (c := env "a") (p := 1) (r := (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])) (s := (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]))
    (k1.self_of_nhds.hasDerivAt) (.of_forall fun v => by rw [L.pow.pow_one])
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingAwayFromBranchCuts]
  read_powers
  refine ⟨fun v => (PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) * (PowerExtension.complexWithHeads E).pow (env "a" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) ((env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])) * ((PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) ((env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExtension.complexWithHeads E).powDefined ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) q := fun q => .inl hb
    have ha : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.power (E := E) (n := env "m") hc.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, hn.congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.body rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.result rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) (env "p") → (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.pow_eq_zpow_mul_weight_mul_pow (c := 1) (p := env "m") (q := (env "m" * env "p")) (s := (env "m" * (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]))) (B := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) hj (by rw [one_mul]) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := fun v => (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) (B := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (c := 1) (p := env "m") (r := (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])) (s := (env "m" * (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])))
    (k1.self_of_nhds.hasDerivAt) (.of_forall fun v => by rw [one_mul])
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  simp only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAwayFromBranchCuts]
  read_powers
  refine ⟨fun v => (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) (env "m")) ((env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"])) * ((PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) ((env "m" * (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]))))⁻¹, ?_, ?_, ?_⟩
  · refine (hw.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, one_zpow]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExtension.complexWithHeads E).powDefined ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) q := fun q => .inl hb
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ((((hn.const_mul (c := env "b") hc.2.2.1)).power (E := E) (n := env "p") hc.2.2.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := env "b") hc.2.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.body rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.result rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExtension.complexWithHeads E).powDefined (env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (env "n") → env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.pow_eq_zpow_mul_weight_mul_pow (c := env "a") (p := env "p") (q := (env "n" * env "p")) (s := (env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))) (B := env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) hj (rfl) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := fun v => env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (B := fun v => env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (c := env "a") (p := env "p") (r := (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])) (s := (env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])))
    (k1.self_of_nhds.hasDerivAt.const_mul _) (.of_forall fun v => rfl)
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewritingAwayFromBranchCuts]
  read_powers
  refine ⟨fun v => (PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]) * (PowerExtension.complexWithHeads E).pow (env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) ((env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])) * ((PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) ((env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    try ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExtension.complexWithHeads E).powDefined (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) q := fun q => .inl hb
    have ha : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

theorem rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ((((hn.const_mul (c := env "b") hc.2.2.1)).power (E := E) (n := env "p") hc.2.2.2.1 (hF.mono fun v hv => by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1)).const_mul (c := env "a") hc.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := env "b") hc.2.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        read_powers
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.body rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.result rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.1.2
  have hval : ∀ v, (PowerExtension.complexWithHeads E).powDefined (env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (env "n") → env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] ∈ Complex.slitPlane → _ := fun v h1 h2 =>
    L.pow_eq_zpow_mul_weight_mul_pow (c := env "a") (p := env "p") (q := (env "n" * env "p")) (s := (env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))) (B := env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) hj (rfl) h1 (.inl h2) (.inl h2) (by ring) (by ring)
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := fun v => env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) (B := fun v => env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (c := env "a") (p := env "p") (r := (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])) (s := (env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])))
    (k1.self_of_nhds.hasDerivAt.const_mul _) (.of_forall fun v => rfl)
    (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).1 (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts]
  read_powers
  refine ⟨fun v => (PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]) * (PowerExtension.complexWithHeads E).pow (env "a" * (PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) (env "p")) ((env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"])) * ((PowerExtension.complexWithHeads E).pow (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) ((env "p" * (env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))))⁻¹, ?_, ?_, ?_⟩
  · refine ((hw.const_mul ((PowerExtension.complexWithHeads E).pow (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]))).congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv (by ring)
  · have h := (hval t (by have := hF.self_of_nhds; first | tauto | exact this.2 | exact this.1 | exact this.2.2 | exact this.2.1 | exact this.1.2 | exact this.1.1 | exact this.2.1.2 | exact this.2.1.1 | exact this.2.2.2 | exact this.2.2.1 | exact this.1.2.2 | exact this.1.2.1) hB.self_of_nhds).2.2
    beta_reduce
    rw [h, hj, L.pow.pow_int]
    ring
  · refine (hF.and hB).mono fun v ⟨hv, hb⟩ => ?_
    have h := hval v (by first | tauto | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1) hb
    have h0 := L.alg.ne_zero _ _ h.2.1
    have hd : ∀ q, (PowerExtension.complexWithHeads E).powDefined (env "b" * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) q := fun q => .inl hb
    have ha : (PowerExtension.complexWithHeads E).powDefined (env "a") ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"]) := by rw [hj]; exact L.pow.int_defined _ j hc.2.1
    repeat' apply And.intro
    all_goals first | exact h0 | exact ha | exact hd _ | exact hc.1.1 | exact h.1 | exact h.2.1 | exact h.2.2 | exact hv.2 | exact hv.1 | exact hv.2.2 | exact hv.2.1 | exact hv.1.2 | exact hv.1.1 | exact hv.2.1.2 | exact hv.2.1.1 | exact hv.2.2.2 | exact hv.2.2.1 | exact hv.1.2.2 | exact hv.1.2.1 | rfl

end OSR.Rubi
