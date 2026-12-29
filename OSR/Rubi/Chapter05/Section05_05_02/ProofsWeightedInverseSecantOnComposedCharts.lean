module

public import OSR.Rubi.Chapter05.Section05_05_02.ProofsInverseSecantOnComposedCharts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Weighted inverse secant and cosecant on the composed chart

The slope guard differentiates the affine function of the composed angle. The
fractional power is differentiated separately, with the exponent extension, not inside
the integer-power derivative binder. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology Section05_05_02

namespace Section05_05_02

abbrev base : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
abbrev up : Expr := .app2 .add (.var "m") (.int 1)
abbrev scale : Expr := .app2 .mul (.var "d") up
abbrev weight : Expr := .pow base (.var "m")
abbrev raisedWeight : Expr := .pow base up
abbrev recipScale : Expr := .pow scale (.int (-1))
abbrev weightedResult (V : Expr) : Expr := .app2 .mul (.app2 .mul raisedWeight V) recipScale
abbrev weightedSlope (V C J : Expr) : Expr :=
  .app2 .add (weightedResult (diffX V)) (.app2 .mul C J)

private theorem holds_weighted_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {V C J : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource (.app2 .mul weight V) (weightedSlope V C J) ∈ cs)
    (hc : zeroOnSource (.app2 .mul weight V) (diffX C) ∈ cs)
    (hm : .ne up (.int 0) ∈ cs) (hd : .ne (.var "d") (.int 0) ∈ cs)
    (hlV : hasOnlyIntegerLiteralExponents V = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (hnA : "I1" ∉ (weightedResult V).varList) (hnC : "I1" ∉ C.varList) :
    ReductionHoldsForAllExponents I P "x" cs (.app2 .mul weight V)
      (.app2 .add (weightedResult V) (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  refine reduction_of_derivative_data hnA hnC fun env hcs t hF => ?_
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have hJ : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J := hA.mono fun _ h => h.1.2.2
  have hAt := hA.self_of_nhds
  have hCt := hC.self_of_nhds
  obtain ⟨dV, sV⟩ := read_slope K hlV rd hAt.1.1.1.2 rfl
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hCt.1 hCt.2
  have dA : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) (weightedResult V) :=
    hA.mp (dV.mono fun v hV h => ⟨⟨h.1.1.1.1, hV⟩, h.1.1.2⟩)
  refine ⟨hJ, dA, dC, ?_, sC⟩
  have hM : env "m" + 1 ≠ 0 := by simpa [up, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hm).2.2
  have hD : env "d" ≠ 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hd).2.2
  have hS := mul_ne_zero hD hM
  let U (v : 𝕜) := env "c" + env "d" * v
  have hU : HasDerivAt U (env "d") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hP : P.powDefined (U t) (env "m" + 1) := by
    simpa [U, raisedWeight, up, base, e, DefinedWithPowers, evalWithPowers] using hAt.1.1.1.1.2.2
  have dW : HasDerivAt (fun v => P.pow (U v) (env "m" + 1))
      ((env "m" + 1) * P.pow (U t) (env "m") * env "d") t := by
    simpa only [Function.comp_def, add_sub_cancel_right] using (K.deriv _ _ hP).comp t hU
  have slope : P.pow (U t) (env "m" + 1) * val t (diffX V) * (env "d" * (env "m" + 1))⁻¹ +
      val t C * val t J = 0 := by
    simpa [weightedSlope, weightedResult, raisedWeight, recipScale, scale, up, base, U, val, e, evalWithPowers,
      K.pow_neg_one] using hAt.2
  refine (((dW.fun_mul sV).mul_const (env "d" * (env "m" + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · change (((env "m" + 1) * P.pow (U t) (env "m") * env "d") * val t V +
      P.pow (U t) (env "m" + 1) * val t (diffX V)) * (env "d" * (env "m" + 1))⁻¹ =
      P.pow (U t) (env "m") * val t V - val t C * val t J
    have eq₁ : ((env "m" + 1) * P.pow (U t) (env "m") * env "d") * val t V *
        (env "d" * (env "m" + 1))⁻¹ = P.pow (U t) (env "m") * val t V := by field_simp
    rw [add_mul, eq₁, eq_neg_of_add_eq_zero_left slope, sub_eq_add_neg]
  · change evalWithPowers I P (e v) raisedWeight * val v V * evalWithPowers I P (e v) recipScale = _
    simp [raisedWeight, up, base, recipScale, scale, U, e, val, evalWithPowers, K.pow_neg_one]

end Section05_05_02

/-- The weighted reduction uses the composed angle and keeps its literal residual divisor. -/
def rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction with
    id := "integration.rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:21"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
          (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1))))
          (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

/-- The weighted reduction uses the composed angle and keeps its literal residual divisor. -/
def rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReduction with
    id := "integration.rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:22"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
          (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1))))
          (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_05_02Rule022LinearPowerTimesLinearInArccscOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

/-- The affine weight with `c=d=m=1` admits constant `u(x)=2` on both nonzero components. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantInverseSecantHeads
    let P := PowerExtension.realWithHeads constantInverseSecantHeads
    let r := rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReductionOnComposedChart,
    rubi05_05_02Rule021LinearPowerTimesLinearInArcsecOfFunctionReduction, zeroOnSource, diffX,
    weightedSlope, weightedResult, raisedWeight, recipScale, base, up, scale, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantInverseSecantHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num
  refine ⟨⟨⟨⟨0, Or.inl (by norm_num)⟩, ⟨0, Or.inl (by norm_num)⟩⟩, fun _ h => ?_⟩,
    ⟨0, Or.inl (by norm_num)⟩⟩
  exact h.mono fun _ hv => hv.imp id fun ⟨hne, _⟩ => ⟨hne, 2, by norm_num⟩

end OSR.Rubi
