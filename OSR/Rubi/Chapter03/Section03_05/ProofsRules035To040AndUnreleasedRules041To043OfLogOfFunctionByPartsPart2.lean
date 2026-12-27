module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules035To040AndUnreleasedRules041To043OfLogOfFunctionByParts
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules031To039OfLogOfFunctionByReduction
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsRules035To040AndUnreleasedRules041To043OfLogOfFunctionByParts

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: integration by parts with a function that is not constant, over ℂ -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_05Rule035LogOfFunctionOverQuadraticByParts` over ℂ, off the branch cut. -/
theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction_holds_complex : rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction, rubi03_05Rule035LogOfFunctionOverQuadraticByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨c1, c2, ⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨⟨h_u, z_u⟩, h_Q⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] = 0 := z_u
      have y_Q := h_Q.mono fun v h => h.elim id (K.ne_zero _ _)
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u, eventually_eventually_nhds.2 y_Q] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_not_eventually_const D_u N_u).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) 
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsNonconstantFunction, rubi03_05Rule035LogOfFunctionOverQuadraticByPartsDifferentiableFunction, rubi03_05Rule035LogOfFunctionOverQuadraticByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨c1, c2, ⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨⟨h_u, z_u⟩, h_Q⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(complexAwayFromLogCut E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (LogDerivativeLaws.complex_away_from_log_cut E).ln_ne _ h
      have h_Q' := h_Q.mono fun v h => h.elim id ((InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _)
      have hs := (h_u).and (z_u.and (h_Q'))
      have hs := hs.self_of_nhds
      exact ⟨c1, c2, ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rubi03_05Rule037FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut. -/
theorem rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_not_eventually_const D_u N_u).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) 
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule037FunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi03_05Rule037FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(complexAwayFromLogCut E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (LogDerivativeLaws.complex_away_from_log_cut E).ln_ne _ h
      have hs := (h_v).and (h_u.and (z_u))
      have hs := hs.self_of_nhds
      exact ⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rubi03_05Rule038FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut. -/
theorem rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u; assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_not_eventually_const D_u N_u).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule038FunctionTimesLogOfFunctionByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule038FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      exact ⟨⟨t, h_u.self_of_nhds⟩, d_u⟩

/-- `rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut. -/
theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u <;> assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_not_eventually_const D_u N_u).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) 
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsDifferentiableFunction, rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(complexAwayFromLogCut E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (LogDerivativeLaws.complex_away_from_log_cut E).ln_ne _ h
      have hs := (h_v).and (h_u.and (z_u))
      have hs := hs.self_of_nhds
      exact ⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "u" [x])) (by assumption)) ?_
          apply d_u <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts` over ℂ, off the branch cut. -/
theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      have y_u : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] = 0 := z_u
      have D_u : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 y_u] with v a0 a1 a2
        apply d_u; assumption
      have N_u := Filter.not_eventually.2 (by apply n_u t <;> assumption)
      subst he
      exact ⟨h_u.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
        (HasNonzeroDerivativeNear.of_not_eventually_const D_u N_u).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_u⟩, -, n_u⟩ := hc
      obtain ⟨h_v, h_u, z_u⟩ := ht
      exact ⟨⟨t, h_u.self_of_nhds⟩, d_u⟩

/-- `rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts` over ℂ, off the branch cuts. -/
theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have y_v : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] = 0 := z_v
      have y_w : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v] = 0 := z_w
      have D_v : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_v <;> assumption
      have N_v := Filter.not_eventually.2 (by apply n_v t <;> assumption)
      have D_w : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_w <;> assumption
      have N_w := Filter.not_eventually.2 (by apply n_w t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨h_v.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const D_v N_v).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · exact ⟨h_w.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const D_w N_w).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) (.ln_off_log E) 
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(complexAwayFromLogCut E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (LogDerivativeLaws.complex_away_from_log_cut E).ln_ne _ h
      have hs := (h_u).and (h_v.and (z_v.and (h_w.and (z_w))))
      have hs := hs.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "v" [x])) (by assumption)) ?_
          apply d_v <;> first | assumption | exact ne _ _ (by assumption)⟩,
        ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "w" [x])) (by assumption)) ?_
          apply d_w <;> first | assumption | exact ne _ _ (by assumption)⟩

/-- `rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts` over ℂ, off the branch cuts. -/
theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction_holds_complex : rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.HoldsForAllExponentsWithHeads rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads, Heads.derivative,
      Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _, K.pow_neg_one, K.pow_two] at hc ht he
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have y_v : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v] = 0 := z_v
      have y_w : ∀ᶠ v in 𝓝 t, ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v] = 0 := z_w
      have D_v : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_v <;> assumption
      have N_v := Filter.not_eventually.2 (by apply n_v t <;> assumption)
      have D_w : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) v := by
        filter_upwards [eventually_eventually_nhds.2 h_u, eventually_eventually_nhds.2 h_v, eventually_eventually_nhds.2 y_v, eventually_eventually_nhds.2 h_w, eventually_eventually_nhds.2 y_w] with v a0 a1 a2 a3 a4
        apply d_w <;> assumption
      have N_w := Filter.not_eventually.2 (by apply n_w t <;> assumption)
      rcases he with rfl | rfl
      · exact ⟨h_v.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const D_v N_v).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · exact ⟨h_w.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const D_w N_w).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => by
      have K := (InterpretationLaws.complex_away_from_log_cut E).pow
      have dd := (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut
      refine sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.ln_off_log E) (.ln_off_log E) 
        (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction.heads]) hE).complex_away_from_log_cut dd)
        fun env hc t ht => ?_
      simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsNonconstantFunction, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsDifferentiableFunction, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
        DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, K.pow_neg_one, K.pow_two] at hc ht ⊢
      obtain ⟨⟨-, d_v⟩, ⟨-, n_v⟩, ⟨-, d_w⟩, -, n_w⟩ := hc
      obtain ⟨⟨h_u, h_v, z_v⟩, h_w, z_w⟩ := ht
      have ne : ∀ (f : String) (v : ℂ), (∀ᶠ x in 𝓝 v, (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn f [x])) →
          ∀ᶠ x in 𝓝 v, ¬(complexAwayFromLogCut E).ext.fn f [x] = 0 := fun _ _ h =>
        h.mono fun _ h => (LogDerivativeLaws.complex_away_from_log_cut E).ln_ne _ h
      have hs := (h_u).and (h_v.and (z_v.and (h_w.and (z_w))))
      have hs := hs.self_of_nhds
      exact ⟨⟨⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "v" [x])) (by assumption)) ?_
          apply d_v <;> first | assumption | exact ne _ _ (by assumption)⟩,
        ⟨t, by tauto⟩, fun v => by
          intros
          refine differentiableAt_ln_complexAwayFromLogCut (Filter.Eventually.self_of_nhds
            (p := fun x => (complexAwayFromLogCut E).lnDefined ((complexAwayFromLogCut E).ext.fn "w" [x])) (by assumption)) ?_
          apply d_w <;> first | assumption | exact ne _ _ (by assumption)⟩

end OSR.Rubi
