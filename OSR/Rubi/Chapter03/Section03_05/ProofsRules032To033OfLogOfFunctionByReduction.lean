module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules001To032OfLogOfFunction
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsRules001To032OfLogOfFunction
import OSR.Toolkit.BranchCutResult

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `ln(u)` and `ln(u)/(a + b x)` over ℂ, off the branch cuts (core v2 layout,
docs/core-v2.md)

The condition is on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_05Rule032LogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is not constant. -/
def rubi03_05Rule032LogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi03_05Rule032LogOfFunctionReduction with
  id := rubi03_05Rule032LogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule032LogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rubi03_05Rule032LogOfFunctionReductionNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 3.5 #25 over ℂ, off the branch cut of `ln(u)`. -/
theorem rubi03_05Rule032LogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads
    rubi03_05Rule032LogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule032LogOfFunctionReductionNonconstantFunction, rubi03_05Rule032LogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, u0⟩ := ht
      have Du := (eventually_eventually_nhds.2 hu).mono fun v h => du v h
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => reductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule032LogOfFunctionReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule032LogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut)
      fun _ hc _ _ c hm => hc c (List.mem_append_left _ hm)

/-- `rubi03_05Rule033LogOfFunctionOverLinearReduction` over ℂ, off the branch cuts, where the inner function is not constant. -/
def rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction : CalculusRule := {rubi03_05Rule033LogOfFunctionOverLinearReduction with
  id := rubi03_05Rule033LogOfFunctionOverLinearReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule033LogOfFunctionOverLinearReduction.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"]))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"])),
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]}

/-- The heads `rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 3.5 #26 over ℂ, off the branch cuts of `ln(u)` and `ln(a + b x)`. -/
theorem rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads
    rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads,
      Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      have hb := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction, rubi03_05Rule033LogOfFunctionOverLinearReduction])
      simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction, rubi03_05Rule033LogOfFunctionOverLinearReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _,
        Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, -, nu⟩ := hc
      obtain ⟨⟨hu, u0⟩, h0⟩ := ht
      have K := PowerDerivativeLaws.complexWithHeads E
      have Du := (eventually_eventually_nhds.2 hu).mono fun v h => du v h
      have Nu := Filter.not_eventually.2
        (nu t hu (u0.mono fun _ h => h) (h0.mono fun _ h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h))
      rcases he with rfl | rfl
      · exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers],
          (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).congr fun v => by simp [evalWithPowers]⟩)
    fun E hE env hc t hF hcut => by
      have rd := (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have hb := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction, rubi03_05Rule033LogOfFunctionOverLinearReduction])
      have du := hc _ (List.mem_cons_self)
      simp [rubi03_05Rule033LogOfFunctionOverLinearReductionNonconstantFunction, rubi03_05Rule033LogOfFunctionOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents,
        evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, dd _,
        K.pow_neg_one] at du hF hcut ⊢
      obtain ⟨⟨hu, lu⟩, -⟩ := hF
      obtain ⟨-, la⟩ := hcut
      have hd := (eventually_eventually_nhds.2 hu).mono fun v h => (rd.derivative_head_defined_and_eq_at h (du.2 v h)).1.2
      have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
      refine ⟨⟨⟨la, du.1, hd⟩, hu, u0.mono fun _ h => .inl h⟩, fun Φ hΦ => ⟨⟨⟨la, hu, lu⟩, .inl hb⟩, ?_⟩⟩
      have H1 := (rd.derivative_head_defined_and_eq_at hu (du.2 t hu)).2
      have lc := LogDerivativeLaws.complex_away_from_log_cut E
      have H2 := hasDerivAt_fun_comp (f := fun v => (complexAwayFromLogCut E).ext.fn "u" [v]) (lc.ln _ lu.self_of_nhds) H1
      have H3 := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (lc.ln _ la.self_of_nhds)
        (((hasDerivAt_id' t).const_mul (env "b")).const_add _)
      refine (((H3.fun_mul H2).mul_const (env "b")⁻¹).fun_add
        ((hΦ.const_mul (env "b")⁻¹).fun_neg)).congr_deriv ?_
      have h1 := mul_inv_cancel₀ hb
      linear_combination (complexAwayFromLogCut E).ln ((complexAwayFromLogCut E).ext.fn "u" [t]) * (env "a" + env "b" * t)⁻¹ * h1

end OSR.Rubi
