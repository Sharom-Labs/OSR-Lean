module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules046To058
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

/-- The release rule without the added denominator test. -/
def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted : CalculusRule := { rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction with
  id := "integration.rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted"
  legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40" }

noncomputable def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted.heads : List HeadSemantics := [Heads.polyLog]

private def poleSample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "m" ∨ s = "e" then -1 else 1

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complex, assignmentWithIntegralValues, Complex.mem_slitPlane_iff])

/-- With `m = e = −1` and all other parameters one, the result divides by zero at a regular source point. -/
theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted_not_holds_real :
    ¬ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have pl := PolyLogDerivativeLaws.real hE
  have K := PowerDerivativeLaws.realWithHeads E
  have p1 (u : ℝ) : (PowerExtension.realWithHeads E).pow u 1 = u := by
    simpa using K.pow_int u 1
  have hzero : ¬ (PowerExtension.realWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  let r := rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted
  have hold := h.2 E hE
  change ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) r.x r.conditions r.body r.result r.integrals at hold
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (poleSample (𝕜 := ℝ)) 1 ?_ ?_ ?_ hold
  · intro i hi
    simp only [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hp : -v < 1 := by linarith
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -v] := (pl.dom 1 (-v)).2 hp
    real_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, Function.update, p1, hv, hv.ne', he, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Real.rpow_one, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · intro Φ
    real_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, p1, K.pow_neg_one, K.pow_two, hzero, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- With `m = e = −1` and all other parameters one, the result divides by zero at a regular source point. -/
theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have pl := PolyLogDerivativeLaws.complex hE
  have K := PowerDerivativeLaws.complexWithHeads E
  have p1 (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 1 = u := by
    simpa using K.pow_int u 1
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  let r := rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted
  have hold := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ hE
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (poleSample (𝕜 := ℂ)) 1 ?_ ?_ ?_ hold
  · intro i hi
    simp only [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · principal_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hn : ∀ᶠ v : ℂ in 𝓝 1, 0 < v.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hn] with v hv
    have hg : v ∈ Complex.slitPlane := Or.inl hv
    have hp : -v ∈ Heads.polyLogPlane := Or.inr (by simp [Complex.neg_re]; linarith)
    have he : E.headDefined ⟨"rubi1", "PolyLog"⟩ [1, -v] := (pl.dom 1 (-v)).2 hp
    principal_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, p1, he, ArgumentsHaveValuesOffCuts, Complex.cpow_one, hv, hg, Complex.slitPlane_ne_zero hg, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · intro Φ
    principal_defined [r, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAsPrinted, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, poleSample, p1, K.pow_neg_one, K.pow_two, hzero, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- At `m = −1`, integrate the logarithmic factor against `1/(d x)` by parts. -/
def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne : CalculusRule :=
  let logArg := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))
  let u := .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln logArg))
  let z := .app2 .mul (.var "e") (.pow (.var "x") (.var "q"))
  let li (s : Expr) := .head ⟨"rubi1", "PolyLog"⟩ (.args [s, z])
  let den : Expr := .app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .mul (.var "n") (.var "d"))
  let u2 : Expr := .app2 .mul u u
  let factor := .pow den (.int (-1))
  { rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne"
    conditions := .eq (.var "m") (.int (-1)) :: rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.conditions
    result := .app2 .mul factor (.app2 .sub (.app2 .mul u2 (li (.var "k"))) (.app2 .mul (.var "q") (.var "I1")))
    integrals := [("I1", .app2 .mul (.app2 .mul u2 (li (.app2 .add (.var "k") (.int (-1))))) (.pow (.var "x") (.int (-1))))]
    offCutComplex := [logArg] }

noncomputable def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.heads : List HeadSemantics := [Heads.polyLog]

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (L : LogDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.conditions rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.body rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.result rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom, K.pow_neg_one, I.toInt?_eq] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
    env "c" = c, env "n" = n at *
  have hm : m = -1 := hcs.1
  subst m
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hq.mono fun _ h => K.ne_zero _ _ h
  have hd : d ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  refine ⟨⟨⟨⟨hn, hl⟩, hq, hD⟩, hx.mono fun _ h => Or.inl h⟩,
    fun Φ H => ⟨⟨Or.inl ⟨hb, hn0, hd⟩, ⟨hn, hl⟩, hq, hD⟩, ?_⟩⟩
  rw [K.pow_neg_one]
  refine ((((hu.fun_mul hu).fun_mul hL).fun_sub (H.const_mul q)).const_mul
    (d⁻¹ * n⁻¹ * (b⁻¹ * 2⁻¹))).congr_deriv ?_
  have ht := hx.self_of_nhds
  field_simp
  ring

end

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne_holds_real : rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.heads, Heads.polyLog], fun E hE =>
    rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (LogDerivativeLaws.real_with_heads E) (PolyLogDerivativeLaws.real hE)⟩

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne_holds_complex : rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF _ he => by
      obtain rfl := List.mem_singleton.1 he
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction])
      have hc : env "c" ≠ 0 := by
        have hval := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h0] using hval.self_of_nhds
      exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    fun E hE env hcs => rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionAtExponentMinusOne_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut hE) env hcs

end OSR.Rubi
