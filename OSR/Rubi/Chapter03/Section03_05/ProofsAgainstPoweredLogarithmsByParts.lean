module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.JumpNoAntiderivative
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

/-! A moving principal logarithm obstructs the written integration-by-parts formula. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def movingLogInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning)] with
    fn := fun name args => if name = "P" then args.headD 0 else 1
    fnDefined := fun _ _ => True }

local macro "moving_log_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, movingLogInterpretation, HeadInterpretation.ofList, lookupMeaning,
    Heads.derivative, Heads.derivativeMeaning, Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, assignmentWithIntegralValues,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_neg_one, Complex.cpow_natCast, Complex.cpow_one, intValue?_eq_some_iff] $[$l]?)

private theorem not_continuousAt_weighted_log {W R : ℂ → ℂ} (hW : ContinuousAt W (-1))
    (hR : ContinuousAt R (-1)) (h0 : W (-1) ≠ 0) :
    ¬ ContinuousAt (fun x => W x * Complex.log x - R x) (-1) := by
  intro h
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  refine ((h.add hR).div hW h0).congr ?_
  filter_upwards [hW.eventually_ne h0] with x hx
  change (W x * Complex.log x - R x + R x) / W x = Complex.log x
  rw [sub_add_cancel, mul_div_cancel_left₀ _ hx]

private def cutPrimitives (name : String) (x : ℂ) : ℂ := if name = "I1" then 2 + x else -x

private theorem cut_primitives_first : HasDerivAt (cutPrimitives "I1") 1 (-1) := by
  change HasDerivAt (fun x : ℂ => 2 + x) 1 (-1)
  exact (hasDerivAt_id (-1 : ℂ)).const_add 2

private theorem cut_primitives_second : HasDerivAt (cutPrimitives "I2") (-1) (-1) := by
  change HasDerivAt (fun x : ℂ => -x) (-1) (-1)
  exact (hasDerivAt_id (-1 : ℂ)).neg

/-- For `P(x)=x`, `Q=1`, `e=0`, `c=d=n=1`, the logarithm jumps at `x=-1`.
The smooth residual terms do not cancel the jump of the written logarithm. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_not_holds_complex :
    ¬ rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads .complex := by
  let r := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun name => if name = "e" then 0 else 1
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads := by
    moving_log_simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, E]
  intro h
  have hOld : SharedIntegralReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    intro c hc
    simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts] at hc
    rcases hc with rfl | rfl <;> moving_log_simp [I, P, E, env]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, I, P, E, env, hv, Function.update]
    exact Or.inr ⟨1, by simp⟩
  have H := (hOld _ hc _ hF) cutPrimitives (by
    rintro i hi
    simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts] at hi
    rcases hi with rfl | rfl <;> moving_log_simp [I, P, E, env, cutPrimitives, r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts]
    · exact cut_primitives_first
    · exact cut_primitives_second)
  apply not_continuousAt_weighted_log (W := fun z => 2 + z) (R := fun z => -z)
    (by fun_prop) (by fun_prop) (by norm_num)
  have Hc := H.2.2.continuousAt
  moving_log_simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, I, P, E, env, cutPrimitives, sub_eq_add_neg] at Hc ⊢
  exact Hc

/-- For `Px=x`, `Qx=1` and `c=n=1`, the logarithm jumps at `x=-1`.
The smooth residual terms do not cancel the jump of the written logarithm. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_not_holds_complex :
    ¬ rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.HoldsForAllExponentsWithHeads rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads .complex := by
  let r := rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun name => if name = "c" ∨ name = "n" ∨ name = "Px1" ∨ name = "Qx0" then 1 else 0
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads := by
    moving_log_simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads, E]
  intro h
  have hOld : SharedIntegralReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, I, P, E, env, hv, Function.update]
    exact Or.inr ⟨1, by simp⟩
  have H := (hOld _ hc _ hF) cutPrimitives (by
    rintro i hi
    simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts] at hi
    rcases hi with rfl | rfl <;> moving_log_simp [I, P, E, env, cutPrimitives, r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts]
    · exact cut_primitives_first
    · exact cut_primitives_second)
  apply not_continuousAt_weighted_log (W := fun z => 2 + z) (R := fun z => -z)
    (by fun_prop) (by fun_prop) (by norm_num)
  have Hc := H.2.2.continuousAt
  moving_log_simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, I, P, E, env, cutPrimitives, sub_eq_add_neg] at Hc ⊢
  exact Hc

private def sourceOnLogCut (s : String) : ℂ :=
  if s = "c" then -1 else if s = "d" then 3 else if s = "m" then 0 else 1

private theorem no_primitive_across_negative_log {f W : ℂ → ℂ} {a : ℂ}
    (hW : ContinuousAt W 1) (h0 : W 1 ≠ 0)
    (he : f =ᶠ[𝓝 1] fun z => W z * (a + Complex.log (-z))) :
    ¬ ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 1, HasDerivAt F (f z) z := by
  apply OSR.Toolkit.no_antiderivative_of_not_continuousAt
  intro hf
  have h : ContinuousAt (fun z : ℂ => W z * (a + Complex.log (-z))) 1 := hf.congr he
  have hlog : ContinuousAt (fun z : ℂ => Complex.log (-z)) 1 := by
    refine (((h.div hW h0).sub (continuousAt_const (y := a)))).congr ?_
    filter_upwards [hW.eventually_ne h0] with z hz
    change W z * (a + Complex.log (-z)) / W z - a = Complex.log (-z)

    rw [mul_div_cancel_left₀ _ hz, add_sub_cancel_left]
  have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := by fun_prop
  have hc := hlog.comp_of_eq hneg (show -(-1 : ℂ) = 1 by simp)
  exact CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
    (by simpa [Function.comp_def] using hc)

private theorem log_cut_source_chart : ∀ᶠ z : ℂ in 𝓝 1,
    z ∈ Complex.slitPlane ∧ 1 + Complex.log (-z) ∈ Complex.slitPlane ∧
    3 + z ∈ Complex.slitPlane ∧ 3 + z ^ 2 ≠ 0 := by
  have hu : ∀ᶠ z : ℂ in 𝓝 1, z ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
  have hnorm : ContinuousAt (fun z : ℂ => 1 + Real.log ‖-z‖) 1 := by
    apply continuousAt_const.add
    apply ContinuousAt.log (by fun_prop)
    norm_num
  have hl := hnorm.eventually (Ioi_mem_nhds (show 0 < 1 + Real.log ‖-(1 : ℂ)‖ by norm_num))
  have ha : ContinuousAt (fun z : ℂ => 3 + z) 1 := by fun_prop
  have hb : ContinuousAt (fun z : ℂ => 3 + z ^ 2) 1 := by fun_prop
  filter_upwards [hu, hl, ha.eventually (Complex.isOpen_slitPlane.mem_nhds
    (show 3 + (1 : ℂ) ∈ Complex.slitPlane from Or.inl (by norm_num))),
    hb.eventually_ne (show 3 + (1 : ℂ)^2 ≠ 0 by norm_num)] with z hz hl ha hb
  exact ⟨hz, Or.inl (by simpa [Complex.add_re, Complex.log_re] using hl), ha, hb⟩

local macro "cut_source_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| moving_log_simp [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.closed, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, Function.update, sourceOnLogCut])

/-- A regular source near `x = 1` can have a principal-log jump, so no complex primitive can cover it. -/
theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads ∧
      (CoverageReading.complex E).SourceAt rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body) v := by
  let r := rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction
  let E := movingLogInterpretation
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads := by
    moving_log_simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, E]
  refine ⟨E, sourceOnLogCut, 1, hAdm, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp [r, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction] at hc
    rcases hc with rfl | rfl <;> cut_source_simp [E]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  · filter_upwards [log_cut_source_chart] with z ⟨hz, hl, ha, hb⟩
    cut_source_simp [r, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, E, hz, hl, ha, hb,
      Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hl]
  · refine no_primitive_across_negative_log (W := fun _ => 1) (a := 1) ?_ (by norm_num) ?_
    · exact continuousAt_const
    · exact .of_forall fun z => by
        cut_source_simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, E, mul_comm]

/-- A regular source near `x = 1` can have a principal-log jump, so no complex primitive can cover it. -/
theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads ∧
      (CoverageReading.complex E).SourceAt rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.body) v := by
  let r := rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction
  let E := movingLogInterpretation
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads := by
    moving_log_simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads, E]
  refine ⟨E, sourceOnLogCut, 1, hAdm, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp [r, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction] at hc
    rcases hc with rfl | rfl | rfl <;> cut_source_simp [E]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  · filter_upwards [log_cut_source_chart] with z ⟨hz, hl, ha, hb⟩
    cut_source_simp [r, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, E, hz, hl, ha, hb,
      Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hl]
  · refine no_primitive_across_negative_log (W := fun z => (3+z)⁻¹) (a := 1) ?_ (by norm_num) ?_
    · apply ContinuousAt.inv₀ (by fun_prop); norm_num
    · exact .of_forall fun z => by
        cut_source_simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, E, mul_comm]

/-- A regular source near `x = 1` can have a principal-log jump, so no complex primitive can cover it. -/
theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads ∧
      (CoverageReading.complex E).SourceAt rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body) v := by
  let r := rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction
  let E := movingLogInterpretation
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads := by
    moving_log_simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, E]
  refine ⟨E, sourceOnLogCut, 1, hAdm, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp [r, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cut_source_simp [E]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  · filter_upwards [log_cut_source_chart] with z ⟨hz, hl, ha, hb⟩
    cut_source_simp [r, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, E, hz, hl, ha, hb,
      Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hl]
  · refine no_primitive_across_negative_log (W := fun _ => 1) (a := 1) ?_ (by norm_num) ?_
    · exact continuousAt_const
    · exact .of_forall fun z => by
        cut_source_simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, E, mul_comm]

/-- A regular source near `x = 1` can have a principal-log jump, so no complex primitive can cover it. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_no_local_antiderivative_complex :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
      E.Admits HeadSemantics.complex rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads ∧
      (CoverageReading.complex E).SourceAt rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts env t ∧
      ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F
        (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.body) v := by
  let r := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts
  let E := movingLogInterpretation
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads := by
    moving_log_simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, E]
  refine ⟨E, sourceOnLogCut, 1, hAdm, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts] at hc
    rcases hc with rfl | rfl <;> cut_source_simp [E]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  · filter_upwards [log_cut_source_chart] with z ⟨hz, hl, ha, hb⟩
    cut_source_simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, E, hz, hl, ha, hb,
      Complex.slitPlane_ne_zero hz, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hl]
  · refine no_primitive_across_negative_log (W := fun z => (3+z^2)⁻¹) (a := 0) ?_ (by norm_num) ?_
    · apply ContinuousAt.inv₀ (by fun_prop); norm_num
    · exact .of_forall fun z => by
        cut_source_simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, E, mul_comm]

end OSR.Rubi
