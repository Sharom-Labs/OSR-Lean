module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerWeights
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev normalizedFunctionArgument : Expr :=
  .fn "F" (.args [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))])

abbrev normalizedFunctionBase : Expr :=
  .app2 .mul normalizedFunctionArgument (.pow (.fn "ff" (.args [.var "c", .var "d"])) (.int (-1)))

abbrev normalizedFunctionSource : Expr :=
  .app2 .mul (.var "a") (.pow normalizedFunctionArgument (.var "p"))

abbrev normalizedFunctionWeight : Expr :=
  .app2 .mul (.pow normalizedFunctionSource (.var "n"))
    (.pow (.pow normalizedFunctionBase (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))

/-- Rescaling an integer power does not introduce a branch cut. -/
private theorem normalized_pow_relation (E : HeadInterpretation ℂ) {f u p a : ℂ} {j : ℤ}
    (hu : u ≠ 0) (hp : p = (j : ℂ)) :
    a * (PowerExtension.complexWithHeads E).pow f p =
      (a * u ^ j) * (PowerExtension.complexWithHeads E).pow (f * u⁻¹) p := by
  let L := InterpretationLaws.complexWithHeads E
  rw [hp, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  have hn := zpow_ne_zero j hu
  field_simp

def rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts : CalculusRule := { rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting with
  id := "integration.rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts"
  result := .app2 .mul normalizedFunctionWeight (.var "I1")
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")])),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [normalizedFunctionArgument]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [normalizedFunctionArgument]) (.args [])]
  offCutComplex := [normalizedFunctionSource, normalizedFunctionBase] }

noncomputable def rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads : List HeadSemantics := [Heads.differentiable, Heads.nonconstant]

/-- Instance: `F(z) = 1 + z`, `ff(c,d) = u(z) = 1`, `k(n) = 0`, `a = d = 1`,
`c = x = 0`, `p = 2`, and `n = 1/4`. -/
theorem rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, Heads.differentiable] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ((hn.power (E := E) (n := env "p") hc.2.2.2.2.2.1 (hF.mono fun v hv => hv.1.2)).const_mul (c := env "a") hc.2.2.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"])⁻¹) (inv_ne_zero hc.2.2.1.2)).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        exact mul_comm _ _
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.body rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.result rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, Heads.differentiable] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"])⁻¹ ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    simp only [normalizedFunctionBase, normalizedFunctionArgument] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.2.1
  let F := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]
  let u := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"]
  have hu : u ≠ 0 := hc.2.2.1.2
  let P := PowerExtension.complexWithHeads E
  let A := fun v => env "a" * P.pow (F v) (env "p")
  let B := fun v => F v * u⁻¹
  have hAn : ∀ᶠ v in 𝓝 t, P.powDefined (A v) (env "n") := hF.mono fun v hv => by
    exact hv.2
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := A) (B := B) (c := env "a" * u ^ j)
    (k1.self_of_nhds.hasDerivAt.mul_const _) (.of_forall fun _ => normalized_pow_relation E hu hj)
    hAn.self_of_nhds (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring : env "n" * env "p" = _)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2,
    rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, normalizedFunctionWeight, normalizedFunctionBase, normalizedFunctionSource, normalizedFunctionArgument]
  read_powers
  refine ⟨_, hw, ?_, ?_⟩
  · change P.pow (A t) (env "n") = (P.pow (A t) (env "n") * (P.pow (B t) (env "n" * env "p"))⁻¹) * P.pow (B t) (env "n" * env "p")
    have hd := L.alg.ne_zero _ _ (.inl hB.self_of_nhds : P.powDefined (B t) (env "n" * env "p"))
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  · filter_upwards [hF, hB] with v hv hb
    have hb' : P.powDefined (B v) (env "n" * env "p") := .inl hb
    have hne := L.alg.ne_zero _ _ hb'
    have hBase := And.intro hv.1.1 (And.intro hc.2.2.1.1 hu)
    have hNew := And.intro hBase hb'

    exact ⟨hNew, ⟨hv, hNew, hne⟩, rfl⟩

def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts : CalculusRule := { rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting with
  id := "integration.rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts"
  result := .app2 .mul normalizedFunctionWeight (.var "I1")
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")])),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [normalizedFunctionArgument]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [normalizedFunctionArgument]) (.args [])]
  offCutComplex := [normalizedFunctionSource, normalizedFunctionBase] }

noncomputable def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads : List HeadSemantics := [Heads.differentiable, Heads.nonconstant]

/-- Instance: `F(z) = 1 + z`, `ff(c,d) = u(z) = 1`, `k(n) = 0`, `a = d = 1`,
`c = x = 0`, `p = 2`, and `n = 1/4`. -/
theorem rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    have L := InterpretationLaws.complexWithHeads E
    have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, Heads.differentiable] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
      (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] := HasNonzeroDerivativeNear.of_not_eventually_const k1
      (by simpa using (rn _).1 hc.2.2.2.2.2.2.2.2.2 t (hF.mono fun v hv => by tauto))
    simp only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ((hn.power (E := E) (n := env "p") hc.2.2.2.2.2.1 (hF.mono fun v hv => hv.2.1.2)).const_mul (c := env "a") hc.2.2.2.1).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
    · refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"])⁻¹) (inv_ne_zero hc.2.2.1.2)).congr fun v => ?_⟩
      · rw [show rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        tauto
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.x = "x" from rfl]
        simp only [normalizedFunctionSource, normalizedFunctionBase, normalizedFunctionArgument]
        read_powers
        exact mul_comm _ _
  change ReductionHoldsForAllExponents _ _ "x" rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.body rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.offCutComplex)
    rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.result rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.integrals
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF' => ?_
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have L := InterpretationLaws.complexWithHeads E
  have rv := differentiableHeadHasItsMeaning_complex (by simp [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts.heads]) hE
  replace hc := L.allConditionsHold_of_conditions hc
  replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  simp only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, Heads.differentiable] at hc hF
  read_powers at hc hF
  have k1 : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]) v :=
    (eventually_eventually_nhds.2 hF).mono fun v hv => (rv _).1 hc.2.2.2.2.2.2.2.1.2 v (hv.mono fun w hw => by tauto)
  have hB : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"])⁻¹ ∈ Complex.slitPlane := hC.mono fun v h => by
    have h1 := (h _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h1
    simp only [normalizedFunctionBase, normalizedFunctionArgument] at h1
    read_powers at h1
    exact h1
  clear hC
  obtain ⟨j, hj⟩ := hc.2.1
  let F := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * v]
  let u := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "ff" [env "c", env "d"]
  have hu : u ≠ 0 := hc.2.2.1.2
  let P := PowerExtension.complexWithHeads E
  let A := fun v => env "a" * P.pow (F v) (env "p")
  let B := fun v => F v * u⁻¹
  have hAn : ∀ᶠ v in 𝓝 t, P.powDefined (A v) (env "n") := hF.mono fun v hv => by
    exact hv.2.2
  have hw := L.hasDerivAt_pow_div_pow_eq_zero_of_eq_const_mul_pow (A := A) (B := B) (c := env "a" * u ^ j)
    (k1.self_of_nhds.hasDerivAt.mul_const _) (.of_forall fun _ => normalized_pow_relation E hu hj)
    hAn.self_of_nhds (.inl hB.self_of_nhds) (.inl hB.self_of_nhds) (by ring : env "n" * env "p" = _)
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2,
    rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAwayFromBranchCuts, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, normalizedFunctionWeight, normalizedFunctionBase, normalizedFunctionSource, normalizedFunctionArgument]
  read_powers
  refine ⟨_, hw, ?_, ?_⟩
  · change (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * P.pow (A t) (env "n") = (P.pow (A t) (env "n") * (P.pow (B t) (env "n" * env "p"))⁻¹) * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] * P.pow (B t) (env "n" * env "p"))
    have hd := L.alg.ne_zero _ _ (.inl hB.self_of_nhds : P.powDefined (B t) (env "n" * env "p"))
    have hh : (P.pow (B t) (env "n" * env "p"))⁻¹ * P.pow (B t) (env "n" * env "p") = 1 := inv_mul_cancel₀ hd
    calc
      _ = _ * ((P.pow (B t) (env "n" * env "p"))⁻¹ * P.pow (B t) (env "n" * env "p")) := by rw [hh, mul_one]
      _ = _ := by ring
  · filter_upwards [hF, hB] with v hv hb
    have hb' : P.powDefined (B v) (env "n" * env "p") := .inl hb
    have hne := L.alg.ne_zero _ _ hb'
    have hBase := And.intro hv.2.1.1 (And.intro hc.2.2.1.1 hu)
    have hNew := And.intro hBase hb'
    exact ⟨⟨hv.1, hNew⟩, ⟨hv.2, hNew, hne⟩, rfl⟩

end OSR.Rubi
