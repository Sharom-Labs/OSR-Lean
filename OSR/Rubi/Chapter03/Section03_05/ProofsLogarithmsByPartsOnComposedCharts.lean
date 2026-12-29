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

/-! Integration by parts for a composed principal logarithm, including constant values on the cut. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section03_05

abbrev logU : Expr := .app1 .ln (.fn "u" (.args [.var "x"]))

/-- Test the derivative of the composed logarithm on the source neighborhoods only. -/
def logDerivativeOnSource (F : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F,
    .app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [logU]) (.args [.var "x"]))]) .nil

/-- A derivative of the composed logarithm forces the written inner derivative to exist.
    This uses `exp(log(u)) = u`, not an off-cut derivative of the outer logarithm. -/
private theorem log_derivatives_of_hasDerivAt {u : ℂ → ℂ} {t : ℂ}
    (h : ∀ᶠ x in 𝓝 t, u x ≠ 0) (hd : DifferentiableAt ℂ (fun x => Complex.log (u x)) t) :
    DifferentiableAt ℂ u t ∧ HasDerivAt (fun x => Complex.log (u x)) (deriv u t * (u t)⁻¹) t := by
  have e := (hd.hasDerivAt.cexp).congr_of_eventuallyEq (h.mono fun _ hv => (Complex.exp_log hv).symm)
  have key := e.deriv
  rw [Complex.exp_log h.self_of_nhds] at key
  refine ⟨e.differentiableAt, hd.hasDerivAt.congr_deriv ?_⟩
  rw [key, mul_comm (u t), mul_assoc, mul_inv_cancel₀ h.self_of_nhds, mul_one]

private theorem log_chart {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ} {F : Expr}
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (hR : ReadsRewrites (FieldInterpretation.complex.withHeadInterpretation E))
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (logDerivativeOnSource F))
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) F) :
    ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun x => Complex.log (E.fn "u" [x])) v := by
  have h := (hR _ _ hc.2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)).mono fun _ hv => hv.1.2
  refine h.mono fun v hv => ?_
  have hh := (rd.dom
    ⟨fun x => Complex.log (E.fn "u" [x]), fun x => E.fnDefined "u" [x] ∧ E.fn "u" [x] ≠ 0⟩ v).mp (by
      simpa [Expr.args, logU, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation] using hv.2.2)
  exact hh.2

end Section03_05

open Section03_05

/-- Preserve the literal formula on the composed-logarithm chart, including stationary values. -/
def rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule031LogOfFunctionReduction with
    id := "integration.rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:24"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .ln (.fn "u" (.args [(.var "x")])))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart, rubi03_05Rule031LogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF ⊢
  simp only [hext] at hF ⊢
  have hu := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨?_, fun Φ hΦ => ⟨hu, ?_⟩⟩
  · exact ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
      hu.1, hu0.mono fun _ h => Or.inl h⟩
  refine ((((hasDerivAt_id' t).fun_mul dL).fun_sub hΦ).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Preserve the literal formula on the composed-logarithm chart, including stationary values. -/
def rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule032LogOfFunctionReduction with
    id := "integration.rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:25"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .ln (.fn "u" (.args [(.var "x")])))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule032LogOfFunctionReductionOnComposedLogarithmChart, rubi03_05Rule032LogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF ⊢
  simp only [hext] at hF ⊢
  have hu := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨?_, fun Φ hΦ => ⟨hu, ?_⟩⟩
  · exact ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
      hu.1, hu0.mono fun _ h => Or.inl h⟩
  refine ((((hasDerivAt_id' t).fun_mul dL).fun_sub hΦ).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg])).congr_deriv ?_
  ring

/-- Preserve the literal formula on the composed-logarithm chart, including stationary values. -/
def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction with
    id := "integration.rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:27"
    conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "b") (.int 0),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app1 .ln (.fn "u" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule034LinearPowerTimesLogOfFunctionReductionOnComposedLogarithmChart, rubi03_05Rule034LinearPowerTimesLogOfFunctionReduction,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF ⊢
  simp only [hext] at hF ⊢
  obtain ⟨hp, hu⟩ := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb hm
  have hm' : env "m" + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hm
  have hp' := hp.mono fun _ h => K.defined_of_eq_add_int 1 h (by push_cast; rfl)
  refine ⟨⟨⟨hp', ⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
    hu.1, hu0.mono fun _ h => Or.inl h⟩,
    fun Φ hΦ => ⟨⟨⟨hp', hu⟩, Or.inl ⟨hb, hm'⟩⟩, ?_⟩⟩
  let z := fun x : ℂ => env "a" + env "b" * x
  let P := PowerExtension.complexWithHeads E
  have hz := K.ne_zero _ _ hp.self_of_nhds
  have hpw : HasDerivAt (fun x => P.pow (z x) (env "m" + 1))
      (env "b" * (env "m" + 1) * P.pow (z t) (env "m")) t := by
    refine (K.hasDerivAt_comp_div (f := z) hp'.self_of_nhds
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a"))).congr_deriv ?_
    have hh := K.pow_add_int _ (env "m") 1 hz
    simp only [Int.cast_one, zpow_one] at hh
    rw [hh]
    dsimp [z, P]
    field_simp [hz]
  let k := (env "m" + 1)⁻¹ * (env "b")⁻¹
  refine ((((hpw.fun_mul dL).mul_const k).fun_sub (hΦ.const_mul k)).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg, k, z, P])).congr_deriv ?_
  dsimp [z, P, k]
  field_simp [hb, hm']
  ring

/-- Integration by parts on neighborhoods where the composed logarithm is differentiable. -/
def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
    id := "integration.rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:40"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsOnComposedLogarithmChart, rubi03_05Rule035LogOfFunctionOverQuadraticByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hΦ ⊢
  simp only [hext] at hF hΦ ⊢
  obtain ⟨hu, hw⟩ := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨⟨hw, ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
    hu.1, hu0.mono fun _ h => Or.inl h⟩⟩, hu, ?_⟩
  refine (((dL.fun_mul hΦ.1).fun_sub hΦ.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg, mul_comm])).congr_deriv ?_
  ring

/-- Integration by parts on neighborhoods where the composed logarithm is differentiable. -/
def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule037FunctionTimesLogOfFunctionByParts with
    id := "integration.rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:37"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart, rubi03_05Rule037FunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hΦ ⊢
  simp only [hext] at hF hΦ ⊢
  obtain ⟨hw, hu⟩ := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨⟨hw, ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
    hu.1, hu0.mono fun _ h => Or.inl h⟩⟩, hu, ?_⟩
  refine (((dL.fun_mul hΦ.1).fun_sub hΦ.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg, mul_comm])).congr_deriv ?_
  ring

/-- Integration by parts on neighborhoods where the composed logarithm is differentiable. -/
def rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05Rule038FunctionTimesLogOfFunctionByParts with
    id := "integration.rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:38"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart_holds_complex :
    rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05Rule038FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart, rubi03_05Rule038FunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hΦ ⊢
  simp only [hext] at hF hΦ ⊢
  obtain ⟨hw, hu⟩ := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨⟨hw, ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
    hu.1, hu0.mono fun _ h => Or.inl h⟩⟩, hu, ?_⟩
  refine (((dL.fun_mul hΦ.1).fun_sub hΦ.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg, mul_comm])).congr_deriv ?_
  ring

/-- Integration by parts on neighborhoods where the composed logarithm is differentiable. -/
def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByParts with
    id := "integration.rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:41"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart_holds_complex :
    rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05UnreleasedRule041FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads .complex :=
  rubi03_05Rule037FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart_holds_complex

/-- Integration by parts on neighborhoods where the composed logarithm is differentiable. -/
def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart : CalculusRule :=
  { rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts with
    id := "integration.rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:42"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))), (.app2 .mul (.int 0) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app1 .ln (.fn "u" (.args [(.var "x")])))]) (.args [(.var "x")])))]) (.args [])] }

noncomputable def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart_holds_complex :
    rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.HoldsForAllExponentsWithHeads
      rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE env hc t hF Φ hΦ => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have hR := reads_rewrites_complex (by simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart.heads]) hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := log_chart rd hR (hc _ List.mem_cons_self) hF
  have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
  have hext : (FieldInterpretation.complex.withHeadInterpretation E).ext = E := rfl
  simp [rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByPartsOnComposedLogarithmChart, rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hlog, evalBodies,
    evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere] at hF hΦ ⊢
  simp only [hext] at hF hΦ ⊢
  obtain ⟨hw, hu⟩ := hF
  have hu0 : ∀ᶠ x in 𝓝 t, E.fn "u" [x] ≠ 0 := hu.2
  have derivatives := (eventually_eventually_nhds.2 hu0).mp
    (hd.mono fun _ h hu => log_derivatives_of_hasDerivAt hu h)
  have dU := derivatives.mono fun _ h => h.1
  have dL := derivatives.self_of_nhds.2
  refine ⟨⟨hw, ⟨⟨⟨t, hu.1.self_of_nhds⟩, hu.1, dU⟩,
    hu.1, hu0.mono fun _ h => Or.inl h⟩⟩, hu, ?_⟩
  refine (((dL.fun_mul hΦ.1).fun_sub hΦ.2).congr_of_eventuallyEq
    (.of_forall fun x => by simp [sub_eq_add_neg, mul_comm])).congr_deriv ?_
  ring

private noncomputable def constantLogHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => -1, fnDefined := fun _ _ => True }

/-- The principal log at a stationary `u=-1` really is admitted on the written domain. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation constantLogHeads
    let P := PowerExtension.complexWithHeads constantLogHeads
    let r := rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  norm_num [rubi03_05Rule031LogOfFunctionReductionOnComposedLogarithmChart, rubi03_05Rule031LogOfFunctionReduction,
    logDerivativeOnSource, constantLogHeads, DefinedSomewhereWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, Expr.args,
    DefinedArguments, evalArguments, DefinedSomewhere, Defined, eval, evalBodiesAsFunctions,
    Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.derivativeMeaning, HeadInterpretation.ofList,
    lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]

end OSR.Rubi
