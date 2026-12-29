module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules019To022
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Inverse secant and cosecant reductions on their composed charts

The printed primitive has an explicit term and a coefficient of an arbitrary residual
primitive. Test both slopes on the source, not an off-cut test on each subexpression. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section05_05_02

abbrev diffX (A : Expr) : Expr :=
  .bind ⟨"calculus1", "diff"⟩ "x" (.args [A]) (.args [.var "x"])

abbrev zeroOnSource (F D : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F, D]) .nil

private abbrev slopeError (F A C J : Expr) : Expr :=
  .app2 .add (diffX A)
    (.app2 .mul (.int (-1)) (.app2 .add F (.app2 .mul (.int (-1)) (.app2 .mul C J))))

theorem zero_on_source {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F D : Expr} {env : String → 𝕜} {t : 𝕜}
    (rw : ReadsRewrites I) (hc : ConditionHoldsWithPowers I P env (zeroOnSource F D))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) D ∧
      evalWithPowers I P (Function.update env "x" v) D = 0 :=
  (rw _ _ hc.2.2 t (hF.mono fun _ h => ⟨trivial, h⟩)).mono fun _ h =>
    ⟨h.1, h.2.symm.trans (by simp [evalWithPowers])⟩

theorem read_slope {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {A : Expr} {env : String → 𝕜} {t s : 𝕜}
    (K : PowerDerivativeLaws I P) (hA : hasOnlyIntegerLiteralExponents A = true)
    (rd : DerivativeHeadHasItsMeaning I)
    (hd : DefinedWithPowers I P (Function.update env "x" t) (diffX A))
    (hs : evalWithPowers I P (Function.update env "x" t) (diffX A) = s) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) A) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) A) s t := by
  have hB := evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K
    (Function.update env "x" t) "x" (b := A.cons .nil) (by simpa [hasOnlyIntegerLiteralExponents] using hA)
  have hd' : (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) A) ∧
      DifferentiableAt 𝕜 (fun v => evalWithPowers I P (Function.update env "x" v) A) t := by
    simpa [diffX, Expr.args, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalWithPowers, evalArgumentsWithPowers, ← hB, evalBodiesAsFunctionsWithPowers, rd.dom] using hd.2.2
  refine ⟨hd'.1, hd'.2.hasDerivAt.congr_deriv ?_⟩
  simpa [diffX, Expr.args, evalWithPowers, evalArgumentsWithPowers,
    evalBodies, (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _ hA).1.1, rd.val] using hs

theorem reduction_of_derivative_data {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F A C J : Expr} {cs : List Condition}
    (hnA : "I1" ∉ A.varList) (hnC : "I1" ∉ C.varList)
    (data : ∀ (env : String → 𝕜), (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) →
      let e := Function.update env "x"
      let val v := evalWithPowers I P (e v)
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) A) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) C) ∧
      HasDerivAt (fun v => val v A) (val t F - val t C * val t J) t ∧
      HasDerivAt (fun v => val v C) 0 t) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  intro env hcs t hF
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  obtain ⟨hJ, dA, dC, sA, sC⟩ := data env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    exact hJ
  have hP := hΦ ("I1", J) (by simp)
  let e' := assignmentWithIntegralValues env ["I1"] Φ "x"
  have fix (v : 𝕜) (B : Expr) (hB : "I1" ∉ B.varList) :=
    evalWithPowers_and_definedWithPowers_congr I P B (ρ := e' v) (ρ' := e v) (by
      intro n hn
      have hh : n ≠ "I1" := fun he => hB (he ▸ hn)
      by_cases hx : n = "x" <;> simp [e, e', assignmentWithIntegralValues, hx, hh])
  have hole (v : 𝕜) : e' v "I1" = Φ "I1" v := by simp [e', assignmentWithIntegralValues]
  refine ⟨dA.mp (dC.mono fun v hvC hvA => ?_), ?_⟩
  · exact ⟨(fix v A hnA).2.1.mpr hvA, (fix v C hnC).2.1.mpr hvC, trivial⟩
  refine ((sA.fun_add (sC.fun_mul hP)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · change val t F - val t C * val t J + (0 * Φ "I1" t + val t C * val t J) = val t F
    ring
  · change evalWithPowers I P (e' v) A + evalWithPowers I P (e' v) C * e' v "I1" = _
    rw [(fix v A hnA).1.1, (fix v C hnC).1.1, hole]

private theorem holds_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F A C J : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource F (slopeError F A C J) ∈ cs) (hc : zeroOnSource F (diffX C) ∈ cs)
    (hlA : hasOnlyIntegerLiteralExponents A = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (hnA : "I1" ∉ A.varList) (hnC : "I1" ∉ C.varList) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  refine reduction_of_derivative_data hnA hnC fun env hcs t hF => ?_
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have hJ : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J := hA.mono fun _ h => h.1.2.2.2.2.2
  have hAt := hA.self_of_nhds
  have hCt := hC.self_of_nhds
  have slope : val t (diffX A) = val t F - val t C * val t J :=
    sub_eq_zero.mp (by simpa [val, e, slopeError, evalWithPowers, sub_eq_add_neg] using hAt.2)
  obtain ⟨dA, sA⟩ := read_slope K hlA rd hAt.1.1 slope
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hCt.1 hCt.2
  exact ⟨hJ, dA, dC, sA, sC⟩

/-- If the printed expression works with every integration constant, neither slope can be
    weakened where a residual primitive exists. -/
theorem slopes_of_arbitrary_residual_constant {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {A C J : 𝕜 → 𝕜} {t j f : 𝕜} (hJ : HasDerivAt J j t)
    (h : ∀ k : 𝕜, HasDerivAt (fun v => A v + C v * (J v + k)) f t) :
    HasDerivAt C 0 t ∧ HasDerivAt A (f - C t * j) t := by
  have hC : HasDerivAt C 0 t := (((h 1).fun_sub (h 0)).congr_deriv (sub_self _)).congr_of_eventuallyEq
    (.of_forall fun _ => by ring)
  have hA := (((h 0).fun_sub (hC.fun_mul hJ)).congr_of_eventuallyEq (.of_forall fun _ => by ring))
  exact ⟨hC, hA.congr_deriv (by ring)⟩

end Section05_05_02

open Section05_05_02

/-- Keep the literal residual where the explicit term and its coefficient have the required slopes. -/
def rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule019ArcsecOfFunctionReduction with
    id := "integration.rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:19"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]) (.args [.var "x"])) (.app2 .mul (.int (-1)) (.app2 .add (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))))))]) (.args []),
      .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))]) (.args [.var "x"]))]) (.args [])] }

noncomputable def rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Keep the literal residual where the explicit term and its coefficient have the required slopes. -/
def rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule020ArccscOfFunctionReduction with
    id := "integration.rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:20"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]) (.args [.var "x"])) (.app2 .mul (.int (-1)) (.app2 .add (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))))))]) (.args []),
      .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))]) (.args [.var "x"]))]) (.args [])] }

noncomputable def rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

namespace Section05_05_02

noncomputable def constantInverseSecantHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 2, fnDefined := fun _ _ => True }

end Section05_05_02

/-- The printed reduction admits the stationary input `u(x) = 2`. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantInverseSecantHeads
    let P := PowerExtension.realWithHeads constantInverseSecantHeads
    let r := rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart,
    rubi05_05_02Rule019ArcsecOfFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantInverseSecantHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num

end OSR.Rubi
