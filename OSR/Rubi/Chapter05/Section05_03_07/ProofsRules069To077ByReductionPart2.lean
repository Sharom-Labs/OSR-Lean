module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules069To077ByReduction
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules071To072OfLinearPowerByReduction
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules071To072
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules069To077ByReduction
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules071To072OfLinearPowerByReduction

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: rules for `arctan(u)` over ℂ, off the branch cut (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_03_07Rule069ArctanOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule069ArctanOfFunctionReduction with
  id := rubi05_03_07Rule069ArctanOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule069ArctanOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction, rubi05_03_07Rule069ArctanOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Du Nu).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule069ArctanOfFunctionReductionNonconstantFunction, rubi05_03_07Rule069ArctanOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule069ArctanOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      exact ⟨⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut lu.self_of_nhds (du v hu u1)⟩

/-- `rubi05_03_07Rule070ArccotOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule070ArccotOfFunctionReduction with
  id := rubi05_03_07Rule070ArccotOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule070ArccotOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction, rubi05_03_07Rule070ArccotOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctan_defined_inv h
      have u0 := zu.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0, eventually_eventually_nhds.2 u1] with v hu u0 u1
        exact du v hu u0 u1
      have Nu := Filter.not_eventually.2 (nu t hu u0 u1)
      subst he
      exact ⟨(hu.and u0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Du Nu u0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule070ArccotOfFunctionReductionNonconstantFunction, rubi05_03_07Rule070ArccotOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule070ArccotOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have u0 := zu.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      exact ⟨⟨t, ⟨hu.self_of_nhds, u0.self_of_nhds⟩, lu.self_of_nhds⟩, fun v hu u0 lu => by
          have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_complexAwayFromLogCut lu.self_of_nhds
            ((du v hu u0 u1).fun_inv u0.self_of_nhds)⟩

/-- `rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction with
  id := rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Du Nu).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionNonconstantFunction, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, c1, c2, c3, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut lu.self_of_nhds (du v hu u1)⟩

/-- `rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction with
  id := rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "u" (.args [.var "x"])) (.int (-1))) (.int 2)))]}

noncomputable def rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, ⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctan_defined_inv h
      have u0 := zu.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0, eventually_eventually_nhds.2 u1] with v hu u0 u1
        exact du v hu u0 u1
      have Nu := Filter.not_eventually.2 (nu t hu u0 u1)
      subst he
      exact ⟨(hu.and u0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Du Nu u0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionNonconstantFunction, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, c3, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, ⟨hu, zu⟩, lu⟩ := ht
      have lu := lu.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have u0 := zu.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      exact ⟨c0, c1, c2, c3, ⟨t, ⟨hu.self_of_nhds, u0.self_of_nhds⟩, lu.self_of_nhds⟩, fun v hu u0 lu => by
          have u1 := (u0.and lu).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          exact differentiableAt_arctan_complexAwayFromLogCut lu.self_of_nhds
            ((du v hu u0 u1).fun_inv u0.self_of_nhds)⟩

/-- `rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction : CalculusRule := {rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with
  id := rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "u" (.args [.var "x"])) (.int 2)))]}

noncomputable def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads
    rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u1 := lu.mono fun _ h => one_add_sq_ne h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u1] with v hu u1
        exact du v hu u1
      have Nu := Filter.not_eventually.2 (nu t hu u1)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Du Nu).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsNonconstantFunction, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsDifferentiableFunction, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u1 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut lu.self_of_nhds (du v hu u1)⟩

/-- `rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction with
  id := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      have v1 := lv.mono fun _ h => one_add_sq_ne h
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hv hw v1 w0
        exact dv v hv hw v1 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v1 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hw hv v1 w0
        exact dw v hw hv hw v1 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v1 w0)
      rcases he with rfl | rfl
      · exact ⟨hv.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_sq Dv Nv).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionNonconstantFunction, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      exact ⟨⟨⟨t, ⟨hv.self_of_nhds, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv lv hw lw => by
          have v1 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut lv.self_of_nhds (dv v hv hw v1 w0)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨hv.self_of_nhds, lv.self_of_nhds⟩⟩, fun v hw lw hv lv => by
          have v1 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (dw v hw hv hw v1 w0)⟩

/-- `rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction with
  id := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [.var "x"])) (.app2 .add (.int 1) (.pow (.fn "v" (.args [.var "x"])) (.int 2)))) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.fn "v" (.args [.var "x"])) (.int (-1))) (.int 2))), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads
    rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨⟨hv, zv⟩, lv⟩, hw, lw⟩ := ht
      have lv := lv.mono fun _ h => arctan_defined_inv h
      have v0 := zv.mono fun _ h => (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one h
      have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (one_add_sq_ne h.2)
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hv hw v0 v1 w0
        exact dv v hv hw v0 v1 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v0 v1 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 v1, eventually_eventually_nhds.2 w0] with v hw hv v0 v1 w0
        exact dw v hw hv hw v0 v1 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v0 v1 w0)
      rcases he with rfl | rfl
      · exact ⟨(hv.and v0).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.one_add_inv_sq Dv Nv v0).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.arctan_off_log E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionNonconstantFunction, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionDifferentiableFunction, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨⟨hv, zv⟩, lv⟩, hw, lw⟩ := ht
      have lv := lv.mono fun _ h => arctan_defined_inv_complexAwayFromLogCut h
      have v0 := zv.mono fun _ h => (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero_of_ne_zero_or_powDefined_neg_one h
      exact ⟨⟨⟨t, ⟨⟨hv.self_of_nhds, v0.self_of_nhds⟩, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv v0 lv hw lw => by
          have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_arctan_complexAwayFromLogCut lv.self_of_nhds
            ((dv v hv hw v0 v1 w0).fun_inv v0.self_of_nhds)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨⟨hv.self_of_nhds, v0.self_of_nhds⟩, lv.self_of_nhds⟩⟩, fun v hw lw hv v0 lv => by
          have v1 := (v0.and lv).mono fun _ h => one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero h.1 (Complex.slitPlane_ne_zero h.2)
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (dw v hw hv hw v0 v1 w0)⟩

end

end OSR.Rubi
