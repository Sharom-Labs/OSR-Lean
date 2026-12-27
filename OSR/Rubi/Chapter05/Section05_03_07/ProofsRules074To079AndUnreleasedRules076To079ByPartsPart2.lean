module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules074To079AndUnreleasedRules076To079ByParts
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules074To079AndUnreleasedRules076To079ByParts

@[expose] public section
noncomputable section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: integration by parts with `arctan` and `ln` of arbitrary functions over ℂ, off the branch cuts

The conditions are on `u + 0 (...)`, which is `u` where the integrand has a value.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ha, la⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a1] with v ha hk a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨ha.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Da Na).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ha, la⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha la hk => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (by apply da v <;> assumption)⟩

/-- `rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv h
      have a0 := za.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1] with v ha hk a0 a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨(ha.and a0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have a0 := za.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha a0 la hk => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩

/-- `rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with
  id := rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .mul (.fn "v" (.args [.var "x"])) (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨-, ⟨-, da⟩, -, na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv h
      have a0 := za.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1] with v ha hk a0 a1
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      subst he
      exact ⟨(ha.and a0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, da⟩, -, _na⟩ := hc
      obtain ⟨hk, ⟨ha, za⟩, la⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have a0 := za.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      exact ⟨c0, ⟨t, by tauto⟩, fun v ha a0 la hk => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩

/-- `rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨ha.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Da Na).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := hw.self_of_nhds
      have s4 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha la hk hw lw => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (by apply da v <;> assumption)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha la => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv h
      have a0 := za.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨(ha.and a0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have a0 := za.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      have s4 := hw.self_of_nhds
      have s5 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha a0 la hk hw lw => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha a0 la => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have a1 := la.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨ha.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Da Na).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ha, la⟩, hw, lw⟩ := ht
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := hw.self_of_nhds
      have s4 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha la hk hw lw => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (by apply da v <;> assumption)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha la => by
          have a1 := la.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (by apply dw v <;> assumption)⟩

/-- `rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
  id := rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _] at hc ht he
      obtain ⟨⟨-, da⟩, ⟨-, na⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv h
      have a0 := za.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Da : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply da v <;> assumption
      have Na := Filter.not_eventually.2 (by apply na t <;> assumption)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 ha, eventually_eventually_nhds.2 hk, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 a0, eventually_eventually_nhds.2 a1, eventually_eventually_nhds.2 w0] with v ha hk hw a0 a1 w0
        apply dw v <;> assumption
      have Nw := Filter.not_eventually.2 (by apply nw t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨(ha.and a0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Da Na a0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, da⟩, ⟨-, _na⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hk, ⟨ha, za⟩, la⟩, hw, lw⟩ := ht
      have la := la.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have a0 := za.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      have s0 := ha.self_of_nhds
      have s1 := hk.self_of_nhds
      have s2 := la.self_of_nhds
      have s3 := a0.self_of_nhds
      have s4 := hw.self_of_nhds
      have s5 := lw.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v ha a0 la hk hw lw => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut la.self_of_nhds (DifferentiableAt.fun_inv (by apply da v <;> assumption) a0.self_of_nhds)⟩,
        ⟨t, by tauto⟩, fun v hw lw hk ha a0 la => by
          have a1 := (a0.and la).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (by apply dw v <;> assumption)⟩

end OSR.Rubi
