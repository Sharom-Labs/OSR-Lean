module

public import OSR.Rubi.Chapter05.Section05_05_02.ProofsInverseSecantOnComposedCharts
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules023To024AndUnreleasedRules023To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Inverse secant and cosecant by parts on composed charts

The derivative of the displayed affine function of the angle must cancel the second
integrand's coefficient of the first primitive. The coefficient of the second primitive
must have zero derivative independently of the first. The reciprocal root is not erased. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology Section05_05_02

private abbrev sharedResult (V C : Expr) : Expr :=
  .app2 .add (.app2 .mul V (.var "I1")) (.app2 .mul C (.var "I2"))

private theorem holds_shared_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {W V C D H G : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource (.app2 .mul W V) (.app2 .add (diffX V) (.app2 .mul C (.app2 .mul D H))) ∈ cs)
    (hc : zeroOnSource (.app2 .mul W V) (diffX C) ∈ cs)
    (hlV : hasOnlyIntegerLiteralExponents V = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (holes : ∀ B ∈ [W, V, C, D, H], "I1" ∉ B.varList ∧ "I2" ∉ B.varList)
    (hG : ∀ ρ, (DefinedWithPowers I P ρ G ↔ DefinedWithPowers I P ρ (sharedResult V C)) ∧
      evalWithPowers I P ρ G = evalWithPowers I P ρ (sharedResult V C)) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs (.app2 .mul W V) G
      [("I1", W), ("I2", .app2 .mul (.app2 .mul (.var "I1") D) H)] := by
  intro env hcs t hF Φ hΦ
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  let e' := assignmentWithIntegralValues env ["I1", "I2"] Φ "x"
  have fix (v : 𝕜) (B : Expr) (hB : B ∈ [W, V, C, D, H]) :=
    evalWithPowers_and_definedWithPowers_congr I P B (ρ := e' v) (ρ' := e v) (by
      intro n hn
      obtain ⟨h₁, h₂⟩ := holes B hB
      have h1 : n ≠ "I1" := fun he => h₁ (he ▸ hn)
      have h2 : n ≠ "I2" := fun he => h₂ (he ▸ hn)
      by_cases hx : n = "x" <;> simp [e, e', assignmentWithIntegralValues, hx, h1, h2])
  have hole₁ (v : 𝕜) : e' v "I1" = Φ "I1" v := by simp [e', assignmentWithIntegralValues]
  have hole₂ (v : 𝕜) : e' v "I2" = Φ "I2" v := by simp [e', assignmentWithIntegralValues]
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have ht := hA.self_of_nhds
  have hSlope : val t (diffX V) = -(val t C * (val t D * val t H)) :=
    eq_neg_of_add_eq_zero_left ht.2
  obtain ⟨dV, sV⟩ := read_slope K hlV rd ht.1.1 hSlope
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hC.self_of_nhds.1 hC.self_of_nhds.2
  have h₁ := hΦ ("I1", W) (by simp)
  have h₂ := hΦ ("I2", .app2 .mul (.app2 .mul (.var "I1") D) H) (by simp)
  change HasDerivAt (Φ "I1") (evalWithPowers I P (e' t) W) t at h₁
  change HasDerivAt (Φ "I2") (e' t "I1" * evalWithPowers I P (e' t) D * evalWithPowers I P (e' t) H) t at h₂
  rw [(fix t W (by simp)).1.1] at h₁
  rw [hole₁, (fix t D (by simp)).1.1, (fix t H (by simp)).1.1] at h₂
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hF.mono fun v hv => (fix v W (by simp)).2.1.mpr hv.1
    obtain rfl := List.mem_singleton.1 hi
    exact hA.mono fun v hv => ⟨⟨trivial, (fix v D (by simp)).2.1.mpr hv.1.2.2.1⟩,
      (fix v H (by simp)).2.1.mpr hv.1.2.2.2⟩
  · exact dV.mp (dC.mono fun v hvC hvV => (hG (e' v)).1.mpr
      ⟨⟨(fix v V (by simp)).2.1.mpr hvV, trivial⟩, (fix v C (by simp)).2.1.mpr hvC, trivial⟩)
  refine (((sV.fun_mul h₁).fun_add (sC.fun_mul h₂)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · change -(val t C * (val t D * val t H)) * Φ "I1" t + val t V * val t W +
      (0 * Φ "I2" t + val t C * (Φ "I1" t * val t D * val t H)) = val t W * val t V
    ring
  · change evalWithPowers I P (e' v) G = _
    rw [(hG (e' v)).2]
    change evalWithPowers I P (e' v) V * e' v "I1" + evalWithPowers I P (e' v) C * e' v "I2" = _
    rw [hole₁, hole₂, (fix v V (by simp)).1.1, (fix v C (by simp)).1.1]

/-- The composed angle and the written coefficient supply the two slopes for integration by parts. -/
def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts with
    id := "integration.rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m:23"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))
          (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))))] }

noncomputable def rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

theorem rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart, rubi05_05_02Rule023FunctionTimesLinearInArcsecOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

/-- The composed angle and the written coefficient supply the two slopes for integration by parts. -/
def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts with
    id := "integration.rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant.m:24"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
          (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))] }

noncomputable def rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- The composed angle and the written coefficient supply the two slopes for integration by parts. -/
def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByParts with
    id := "integration.rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:23"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
          (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))] }

noncomputable def rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02UnreleasedRule023FunctionTimesLinearInArcsecOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- The composed angle and the written coefficient supply the two slopes for integration by parts. -/
def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByParts with
    id := "integration.rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:24"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))
          (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
        (diffX (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))))] }

noncomputable def rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02UnreleasedRule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Integration by parts admits the stationary input `u(x) = 2` and the constant weight `v(x) = 2`. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantInverseSecantHeads
    let P := PowerExtension.realWithHeads constantInverseSecantHeads
    let r := rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByPartsOnComposedChart,
    rubi05_05_02Rule024FunctionTimesLinearInArccscOfFunctionByParts, zeroOnSource, diffX, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantInverseSecantHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num

end OSR.Rubi
