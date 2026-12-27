module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules020To039OfLogOfFunctionByReduction
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_05.ProofsRules020To039OfLogOfFunctionByReduction
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: rules for `ln(u)` over ℂ, off the branch cut (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_05Rule031LogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05Rule031LogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi03_05Rule031LogOfFunctionReduction with
  id := rubi03_05Rule031LogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule031LogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

noncomputable def rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi03_05Rule031LogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads
    rubi03_05Rule031LogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction, rubi03_05Rule031LogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      have u0 := lu.mono fun _ h => h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0] with v hu u0
        exact du v hu u0
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule031LogOfFunctionReductionNonconstantFunction, rubi03_05Rule031LogOfFunctionReductionDifferentiableFunction, rubi03_05Rule031LogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨hu, lu⟩ := ht
      exact ⟨⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lu.self_of_nhds (du v hu u0)⟩

/-- `rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction with
  id := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

noncomputable def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads
    rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction, rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨c0, c1, c2, ⟨-, du⟩, -, nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      have u0 := lu.mono fun _ h => h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 u0] with v hu u0
        exact du v hu u0
      have Nu := Filter.not_eventually.2 (nu t hu u0)
      subst he
      exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionNonconstantFunction, rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨c0, c1, c2, ⟨-, du⟩, -, _nu⟩ := hc
      obtain ⟨-, hu, lu⟩ := ht
      exact ⟨c0, c1, c2, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu => by
          have u0 := lu.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lu.self_of_nhds (du v hu u0)⟩

/-- `rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction : CalculusRule := {rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction with
  id := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))),
      ((.fn "w" (.args [.var "x"])), (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

noncomputable def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads
    rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction, rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _, dn _, Complex.cpow_ofNat, Complex.cpow_neg_one] at hc ht he
      obtain ⟨⟨-, dv⟩, ⟨-, nv⟩, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      have v0 := lv.mono fun _ h => h
      have w0 := lw.mono fun _ h => h
      have Dv : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 w0] with v hv hw v0 w0
        exact dv v hv hw v0 w0
      have Nv := Filter.not_eventually.2 (nv t hv hw v0 w0)
      have Dw : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 hw, eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 v0, eventually_eventually_nhds.2 w0] with v hw hv v0 w0
        exact dw v hw hv hw v0 w0
      have Nw := Filter.not_eventually.2 (nw t hw hv hw v0 w0)
      rcases he with rfl | rfl
      · exact ⟨hv.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dv Nv).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩
      · exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by
            simp [evalWithPowers, evalArgumentsWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one]⟩)
    fun E hE => by
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine reductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E)
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionNonconstantFunction, rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined,
        DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd _] at hc ht ⊢
      obtain ⟨⟨-, dv⟩, ⟨-, _nv⟩, ⟨-, dw⟩, -, _nw⟩ := hc
      obtain ⟨⟨hv, lv⟩, hw, lw⟩ := ht
      exact ⟨⟨⟨t, ⟨hv.self_of_nhds, lv.self_of_nhds⟩, ⟨hw.self_of_nhds, lw.self_of_nhds⟩⟩, fun v hv lv hw lw => by
          have v0 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lv.self_of_nhds (dv v hv hw v0 w0)⟩,
        ⟨t, ⟨hw.self_of_nhds, lw.self_of_nhds⟩, ⟨hv.self_of_nhds, lv.self_of_nhds⟩⟩, fun v hw lw hv lv => by
          have v0 := lv.mono fun _ h => Complex.slitPlane_ne_zero h
          have w0 := lw.mono fun _ h => Complex.slitPlane_ne_zero h
          exact differentiableAt_ln_complexAwayFromLogCut lw.self_of_nhds (dw v hw hv hw v0 w0)⟩

/-- `rubi03_05Rule036ExpTimesLogOfFunctionReduction` over ℂ where the inner function is differentiable.  No point is left out: `u^(a x)` has a
value on the cut only where `a x` is an integer, and `u` is then off the cut around the point, so at the
point too. -/
def rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction : CalculusRule := {rubi03_05Rule036ExpTimesLogOfFunctionReduction with
  id := rubi03_05Rule036ExpTimesLogOfFunctionReduction.id ++ "DifferentiableFunction"
  conditions := rubi03_05Rule036ExpTimesLogOfFunctionReduction.conditions ++ predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩]
    [((.fn "u" (.args [.var "x"])), (.pow (.fn "u" (.args [.var "x"])) (.int (-1))))]}

noncomputable def rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.heads rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE
      have h := reductionHoldsForAllExponents_awayFromBranchCuts (x := "x") (F := rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.body)
        (G := rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.result) (ints := rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.integrals)
        (cs := rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.conditions) (es := [.fn "u" (.args [.var "x"])])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (reductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
          (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) (fun u p hu => ⟨.inl hu, Complex.cpow_def_of_ne_zero
            (Complex.slitPlane_ne_zero hu) p⟩) Complex.hasDerivAt_exp
          (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.heads]) hE).complex_away_from_log_cut dd.complex_away_from_log_cut)
          fun env hc t ht => by
            simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableLogarithm, rubi03_05Rule036ExpTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers,
              DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
              DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (InterpretationLaws.complex_away_from_log_cut E).pow, dd.complex_away_from_log_cut _] at hc ht ⊢
            obtain ⟨c0, -, du⟩ := hc
            obtain ⟨-, hu, lu⟩ := ht
            exact ⟨c0, ⟨t, hu.self_of_nhds, lu.self_of_nhds⟩, fun v hu lu =>
              differentiableAt_ln_complexAwayFromLogCut lu.self_of_nhds
                (du v hu (lu.mono fun _ h => Complex.slitPlane_ne_zero h))⟩)
      intro env hc t ht
      have hcut : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) (undefinedOnBranchCutsOf rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction.body
            [.fn "u" (.args [.var "x"])]) := by
        have hc' := hc
        have ht' := ht
        simp [rubi03_05Rule036ExpTimesLogOfFunctionReductionDifferentiableFunction, rubi03_05Rule036ExpTimesLogOfFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
          evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E), dd _] at hc' ht'
        obtain ⟨c0, -, du⟩ := hc'
        obtain ⟨⟨-, hp⟩, hu, h0⟩ := ht'
        have hint : ∀ᶠ v in 𝓝[≠] t, ¬∃ k : ℤ, env "a" * v = k :=
          eventually_mul_ne_int c0 t
        have hs : ∀ᶠ v in 𝓝[≠] t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] ∈ Complex.slitPlane := by
          filter_upwards [hint, nhdsWithin_le_nhds hp] with v h1 h2
          exact h2.resolve_right fun h => h1 h.2
        have hD : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
          filter_upwards [eventually_eventually_nhds.2 hu, eventually_eventually_nhds.2 h0] with v hu h0
          exact du v hu h0
        have hst := mem_slitPlane_of_punctured hD h0.self_of_nhds hs
        filter_upwards [ht, hu, hD.self_of_nhds.continuousAt.eventually
          (Complex.isOpen_slitPlane.mem_nhds hst)] with v h1 h2 h3
        refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨h1, fun e he => ?_⟩
        obtain rfl := List.mem_singleton.1 he
        exact ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h2, by
          simp only [evalWithPowers, evalArgumentsWithPowers, Function.update_self]; exact h3⟩
      have h' := h env hc t hcut
      rwa [evalWithPowers_undefinedOnBranchCutsOf] at h'⟩

end

end OSR.Rubi
