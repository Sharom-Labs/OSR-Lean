module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.ProofsRules027To028OfDerivativeAndPolylogOfFunction
public import OSR.Rubi.Chapter08.Section08_08.StatedRules027To028
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_08.ProofsRules027To028OfDerivativeAndPolylogOfFunction
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: a logarithm times a polylogarithm, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 8.8 #26 over ℂ, off the branch cut of `ln(w)`, where `w` is not constant. -/
def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction : CalculusRule := {rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction with
  id := rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.id ++ "NonconstantFunction"
  conditions := rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.fn "w" (.args [(.var "x")])),
        (.pow (.app2 .mul (.fn "w" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1))))]
  offCutComplex := [(.fn "w" (.args [(.var "x")]))]}

noncomputable def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads
    rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads, Heads.polyLog, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads]) hE
      have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads]) hE
      have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads]) hE
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hD.val, hD.dom, dd _] at hc ht he
      obtain ⟨-, ⟨-, dw⟩, -, nw⟩ := hc
      obtain ⟨⟨⟨⟨hv0, -, -⟩, hv, v0⟩, hw, w0⟩, -, -⟩ := ht
      have v0 := v0.mono fun v h => h.elim id (K.ne_zero _ _)
      have w0 := w0.mono fun v (h : _ ≠ 0) => h
      have Dw := hw.eventually_nhds.mono fun v h => dw v h
      have Nw := Filter.not_eventually.2 (nw t hw hv w0 v0)
      subst he
      exact ⟨hw.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Dw Nw).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩)
    fun E hE => reductionHoldsForAllExponents_append_conditions (rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut
      (differentiableHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionNonconstantFunction.heads]) hE).complex_away_from_log_cut hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane)

end

end OSR.Rubi
