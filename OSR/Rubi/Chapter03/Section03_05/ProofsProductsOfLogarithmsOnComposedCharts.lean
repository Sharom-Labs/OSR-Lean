module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.RewrittenFunctions

@[expose] public section
noncomputable section

/-! The explicit product of logarithms is differentiated as a whole. A factor of zero may
    annihilate a branch jump; the written residuals must still have values. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section03_05

abbrev diffAtX (F : Expr) : Expr :=
  .bind ⟨"calculus1", "diff"⟩ "x" (.args [F]) (.args [.var "x"])

abbrev logFn (s : String) : Expr := .app1 .ln (.fn s (.args [.var "x"]))

abbrev logProduct : Expr := .app2 .mul (logFn "v") (logFn "w")

abbrev logSlope (s : String) : Expr :=
  .app2 .mul (diffAtX (.fn s (.args [.var "x"]))) (.pow (.fn s (.args [.var "x"])) (.int (-1)))

abbrev logProductSlope : Expr :=
  .app2 .add (.app2 .mul (logFn "w") (logSlope "v")) (.app2 .mul (logFn "v") (logSlope "w"))

/-- The displayed local slope, with both residual domains, on every source neighborhood. -/
def slopeOnSource (F A J : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F,
    .app2 .add (diffAtX A) (.app2 .mul (.int (-1)) J)]) .nil

private theorem slope_chart {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ} {F A J : Expr}
    (hR : ReadsRewrites (FieldInterpretation.complex.withHeadInterpretation E))
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (slopeOnSource F A J))
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) F) :
    ∀ᶠ v in 𝓝 t,
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) (diffAtX A) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) J ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) (diffAtX A) =
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) J := by
  refine (hR _ _ hc.2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)).mono fun v hv => ?_
  refine ⟨hv.1.1, hv.1.2.2, ?_⟩
  exact sub_eq_zero.mp (by simpa [evalWithPowers, sub_eq_add_neg] using hv.2.symm)

end Section03_05

open Section03_05

/-- Use the slope of the explicit product, not independent branch tests on its factors. -/
def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart : CalculusRule :=
  { rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction with
    id := "integration.rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:29"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))]) (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])] }

noncomputable def rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart_holds_complex :
    rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := slope_chart hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05Rule039TwoFactorsOfLogOfFunctionReductionOnComposedProductChart, rubi03_05Rule039TwoFactorsOfLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffAtX,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hd ⊢
  obtain ⟨⟨_, _, hD⟩, hJ, hval⟩ := hd
  refine ⟨⟨hJ.1.2, hJ.2⟩, fun Φ hΦ₁ hΦ₂ => ⟨hF, ?_⟩⟩
  have d := hD.self_of_nhds.hasDerivAt.congr_deriv hval.self_of_nhds
  refine (((d.fun_sub hΦ₁).fun_sub hΦ₂).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Use the slope of the explicit product, not independent branch tests on its factors. -/
def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart : CalculusRule :=
  { rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts with
    id := "integration.rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:40"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))]) (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1))))))))]) (.args [])] }

noncomputable def rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart_holds_complex :
    rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := slope_chart hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart, rubi03_05Rule040FunctionTimesTwoFactorsOfLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffAtX,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hd hΦ ⊢
  obtain ⟨⟨_, hlogs, hD⟩, hJ, hval⟩ := hd
  refine ⟨?_, hlogs, ?_⟩
  · tauto
  have d := hD.self_of_nhds.hasDerivAt.congr_deriv hval.self_of_nhds
  refine ((((d.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Use the slope of the explicit product, not independent branch tests on its factors. -/
def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart : CalculusRule :=
  { rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts with
    id := "integration.rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:43"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")]))))]) (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app1 .ln (.fn "w" (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1))))))))]) (.args [])] }

noncomputable def rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart_holds_complex :
    rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.HoldsForAllExponentsWithHeads
      rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := slope_chart hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByPartsOnComposedProductChart, rubi03_05UnreleasedRule043FunctionTimesTwoFactorsOfLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffAtX,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hd hΦ ⊢
  obtain ⟨⟨_, hlogs, hD⟩, hJ, hval⟩ := hd
  refine ⟨?_, hlogs, ?_⟩
  · tauto
  have d := hD.self_of_nhds.hasDerivAt.congr_deriv hval.self_of_nhds
  refine ((((d.fun_mul hΦ.1).fun_sub hΦ.2.1).fun_sub hΦ.2.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Use the slope of the explicit product, not independent branch tests on its factors. -/
def rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart : CalculusRule :=
  { rubi03_05Rule033LogOfFunctionOverLinearReduction with
    id := "integration.rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26"
    conditions := [.ne (.var "b") (.int 0),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.fn "u" (.args [(.var "x")]))))]) (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))]) (.args [])] }

noncomputable def rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart_holds_complex :
    rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := slope_chart hR (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  simp [rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart, rubi03_05Rule033LogOfFunctionOverLinearReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, diffAtX,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hd ⊢
  obtain ⟨⟨_, hlogs, hD⟩, ⟨_, h1⟩, hval⟩ := hd
  have hb := hc _ List.mem_cons_self
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  refine ⟨h1, fun Φ hΦ => ⟨⟨hlogs, Or.inl hb⟩, ?_⟩⟩
  have d := hD.self_of_nhds.hasDerivAt.congr_deriv hval.self_of_nhds
  refine (((d.mul_const (env "b")⁻¹).fun_sub (hΦ.const_mul (env "b")⁻¹)).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  field_simp [hb]
  ring

private noncomputable def logProductChartHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- The zero logarithm annihilates the jump of the moving affine logarithm at `x=0`. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation logProductChartHeads
    let P := PowerExtension.complexWithHeads logProductChartHeads
    let r := rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "b" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body := by
  norm_num [rubi03_05Rule033LogOfFunctionOverLinearReductionOnComposedProductChart,
    rubi03_05Rule033LogOfFunctionOverLinearReduction, slopeOnSource, diffAtX, logProductChartHeads,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedSomewhereWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers,
    Expr.args, DefinedArguments, evalArguments, DefinedSomewhere, Defined, eval, evalBodies,
    evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.derivativeMeaning,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  have witness : (-1 : ℂ) + 0 ≠ 0 := by norm_num
  refine ⟨⟨⟨0, Or.inl witness⟩, ⟨0, ⟨⟨0, witness⟩, ?_⟩, Or.inl witness, witness⟩⟩, ?_⟩
  · exact ((continuousAt_const.add continuousAt_id).eventually_ne witness)
  · intro t h
    have hn := h.mono fun _ hv => hv.elim id ((PowerDerivativeLaws.complexWithHeads logProductChartHeads).ne_zero _ _)
    exact ⟨⟨⟨0, witness⟩, hn⟩, h, hn⟩

end OSR.Rubi
