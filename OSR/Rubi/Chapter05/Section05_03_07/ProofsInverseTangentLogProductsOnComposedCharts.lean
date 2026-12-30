module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! The inverse-angle and logarithm factors use the slope of their written product.
    Neither factor must be nonconstant, and the literal residual domains are preserved. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes Filter Topology

/-- A test of the displayed slope on the source neighborhoods. -/
private theorem product_slope_chart {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {t : 𝕜} {F A J : Expr}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hR : ReadsRewrites I)
    (hl : hasOnlyIntegerLiteralExponents A = true)
    (hc : ConditionHoldsWithPowers I P env
      (zeroOnSource F (.app2 .add (diffX A) (.app2 .mul (.int (-1)) J))))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    let e := Function.update env "x"
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) A) ∧
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J) ∧
    HasDerivAt (fun v => evalWithPowers I P (e v) A) (evalWithPowers I P (e t) J) t := by
  have h := zero_on_source hR hc hF
  have ht := h.self_of_nhds
  have eq := sub_eq_zero.mp (by simpa [evalWithPowers, sub_eq_add_neg] using ht.2)
  obtain ⟨dA, sA⟩ := read_slope K hl rd ht.1.1 eq
  exact ⟨dA, h.mono (fun _ hv => hv.1.2.2), sA⟩

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction with
    id := "integration.rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:72"
    conditions := [zeroOnSource (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1))))))))] }

noncomputable def rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA ⊢
  refine ⟨?_, fun Φ hΦ₁ hΦ₂ => ⟨dF, ?_⟩⟩
  · tauto
  refine (((dA.fun_sub hΦ₁).fun_sub hΦ₂).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReductionOnComposedChart, rubi05_03_07Rule076ArctanOfFunctionTimesLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA ⊢
  refine ⟨?_, fun Φ hΦ₁ hΦ₂ => ⟨dF, ?_⟩⟩
  · tauto
  refine (((dA.fun_sub hΦ₁).fun_sub hΦ₂).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction with
    id := "integration.rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:73"
    conditions := [zeroOnSource (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1))))))))] }

noncomputable def rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA ⊢
  refine ⟨?_, fun Φ hΦ₁ hΦ₂ => ⟨dF, ?_⟩⟩
  · tauto
  refine (((dA.fun_add hΦ₁).fun_sub hΦ₂).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReductionOnComposedChart, rubi05_03_07Rule077ArccotOfFunctionTimesLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA ⊢
  refine ⟨?_, fun Φ hΦ₁ hΦ₂ => ⟨dF, ?_⟩⟩
  · tauto
  refine (((dA.fun_add hΦ₁).fun_sub hΦ₂).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
    id := "integration.rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:78"
    conditions := [zeroOnSource (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))))] }

noncomputable def rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07Rule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
    id := "integration.rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:79"
    conditions := [zeroOnSource (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))))] }

noncomputable def rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_add hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07Rule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_add hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts with
    id := "integration.rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:78"
    conditions := [zeroOnSource (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app1 .arctan (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))))] }

noncomputable def rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07UnreleasedRule078FunctionTimesArctanOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Keep the literal product reduction wherever the whole product has the required slope. -/
def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts with
    id := "integration.rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:79"
    conditions := [zeroOnSource (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))
      (.app2 .add (diffX (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))))
        (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app1 .arctan (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))))] }

noncomputable def rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_add hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

theorem rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have hR := reads_rewrites_real (by simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart.heads]) hE
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨dF, dJ, dA⟩ := product_slope_chart K rd hR (by decide) (hc _ List.mem_cons_self) hF
  simp [rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByPartsOnComposedChart, rubi05_03_07UnreleasedRule079FunctionTimesArccotOfFunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffX, Expr.args,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, evalBodies, evalBodiesAsFunctions,
    eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF dJ dF dA hΦ ⊢
  refine ⟨?_, dF, ?_⟩
  · tauto
  refine ((((dA.fun_mul hΦ.1).fun_add hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

end OSR.Rubi
