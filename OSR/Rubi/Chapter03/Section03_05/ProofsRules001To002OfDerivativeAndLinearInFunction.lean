module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules001To032OfLogOfFunction
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsRules001To032OfLogOfFunction
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `Li₂(1 - v)`, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.5 #33 over ℂ, off the branch cut of `ln(v)`, where `v` is not constant. -/
def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction : CalculusRule := {rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm with
  id := rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "v" (.args [(.var "x")])),
        (.pow (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))]
  offCutComplex := [(.fn "v" (.args [(.var "x")]))]}

noncomputable def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads
    rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads, Heads.polyLog, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads]) hE
      have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hD.val, hD.dom] at hc ht he
      obtain ⟨-, -, nv⟩ := hc
      obtain ⟨⟨⟨-, -, Dv⟩, -, v1⟩, hv, v0⟩ := ht
      have v1 := v1.mono fun v h => h.elim id (K.ne_zero _ _)
      have v0 := v0.mono fun v (h : _ ≠ 0) => h
      have Nv := Filter.not_eventually.2 (nv t hv v0 v1)
      subst he
      exact ⟨hv.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dv Nv).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => antiderivativeHoldsForAllExponents_append_conditions (rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedFormNonconstantFunction.heads]) hE).complex_away_from_log_cut hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane)

/-- RUBI 3.5 #34 over ℂ, off the branch cuts of `ln(u)` and `ln(v)`, where neither is constant. -/
def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction : CalculusRule := {rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction with
  id := rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [(.var "x")])),
        (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))),
      ((.fn "v" (.args [(.var "x")])),
        (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [(.var "x")])), (.fn "v" (.args [(.var "x")]))]}

noncomputable def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads
    rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads, Heads.polyLog, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads]) hE
      have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads]) hE
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hD.val, hD.dom, dd _] at hc ht he
      obtain ⟨-, ⟨-, du⟩, -, ⟨-, nu⟩, -, nv⟩ := hc
      obtain ⟨⟨⟨hu, u0⟩, hv, v0⟩, ⟨-, -, Dv⟩, -, v1⟩ := ht
      have v1 := v1.mono fun v h => h.elim id (K.ne_zero _ _)
      have v0 := v0.mono fun v (h : _ ≠ 0) => h
      have u0 := u0.mono fun v (h : _ ≠ 0) => h
      have Du := hu.eventually_nhds.mono fun v h => du v h
      have Nu := Filter.not_eventually.2 (nu t hu hv u0 v0 v1)
      have Nv := Filter.not_eventually.2 (nv t hv hu hv u0 v0 v1)
      rcases he with rfl | rfl
      · exact ⟨hu.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩
      · exact ⟨hv.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dv Nv).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => reductionHoldsForAllExponents_append_conditions (rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane)

end

end OSR.Rubi
