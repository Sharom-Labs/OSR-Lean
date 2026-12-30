module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules009To014
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules009To014OfSqrtOfQuadraticBinomialInSinInClosedForm -- shake: keep (the export discovers the existing complex proof here)
import OSR.Toolkit.RealEllipticPathWitness
import OSR.Toolkit.BranchCuts

import OSR.Toolkit.FoldedSineAmplitude
public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter04.Section04_01_07.ProofsEllipticSineIntegralsOnWrittenPath

@[expose] public section

/-! # Real sine primitives outside the printed elliptic path -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Heads OSR.Toolkit Filter Topology

/-- The source has real values near the witness, but the elliptic path from zero crosses a negative radicand. -/
theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_not_holds_real :
    ¬ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
  have H := EllipticFHeadHasItsMeaning.real hE
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.conditions rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.body rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.result at hr
  have hr' := (hr ellipticPathSample ?_ 0 ?_).1.self_of_nhds
  · have hp := not_realEllipticDomain_pi (m := 2) (by norm_num)
    have hdom : ¬ RealEllipticDomain Real.pi (2) := by
      exact hp
    apply hdom
    real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, H.dom, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one,
      Function.update, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hr'
    exact (H.dom _ _).1 hr'

  · real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · filter_upwards [eventually_pos_quadratic_sine] with v hv
    real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, intValue?_eq_some_iff, hv.le,
      (Real.sqrt_pos.2 hv).ne']
    constructor
    · linarith
    · right; left; linarith

/-- The printed selector omits the two nonzero tests in the encoded rule. -/
def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm with
    id := "integration.rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted"
    conditions := [.gt (.var "a") (.int 0)] }

noncomputable def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.heads : List HeadSemantics := [ellipticE]

/-- The printed elliptic path can be undefined even at nonzero slope and positive source radicand. -/
theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
  have H := EllipticEHeadHasItsMeaning.real hE
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.conditions rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.result at hr
  have hr' := (hr ellipticPathSample ?_ 0 ?_).1.self_of_nhds
  · real_defined [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, H.dom, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one,
      Function.update, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hr'
    have hd : RealEllipticEDomain Real.pi 2 := (H.dom _ _).1 hr'
    exact hd.elim (by norm_num) (not_realEllipticDomain_pi (by norm_num))
  · real_defined [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads]
  · filter_upwards [eventually_pos_quadratic_sine] with v hv
    real_defined [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, intValue?_eq_some_iff, hv.le]
    linarith


/-- With zero slope the source is constant, so its primitive is the source times `x`. -/
def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope : CalculusRule :=
  { rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted with
    id := "integration.rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope"
    result := .app2 .mul (.var "x") rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body
    conditions := [.eq (.var "f") (.int 0), .gt (.var "a") (.int 0)] }

theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope_holds_real :
    rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope.HoldsForAllExponents .real := by
  intro env hc x hF
  have hf : env "f" = 0 := by
    simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
  let F := evalWithPowers FieldInterpretation.real PowerExtension.real env rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body
  have hEval (v : ℝ) : evalWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body = F := by
    simp [F, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, evalWithPowers, Function.update, hf, FieldInterpretation.real]
  refine ⟨hF.mono (fun _ hv => ⟨trivial, hv⟩), ?_⟩
  change HasDerivAt (fun v => v * evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update env "x" v) rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body)
    (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" x) rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.body) x
  simpa only [hEval, id, one_mul] using (hasDerivAt_id' x).mul_const F

/-- When `a+b<0`, wrap the phase to the nearest real lobe before evaluating `EllipticE`. -/
def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase : CalculusRule :=
  { rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted with
    id := "integration.rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase"
    result := .app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "f") (.int (-1))))
      (.head ⟨"rubi1", "EllipticE"⟩ (.args [.app1 .arctan (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        .app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))]))
    conditions := [.gt (.var "a") (.int 0), .ne (.var "f") (.int 0), .gt (.int 0) (.app2 .add (.var "a") (.var "b"))] }

noncomputable def rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase.heads : List HeadSemantics := [ellipticE]

set_option linter.unusedSimpArgs false in
theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase_holds_real :
    rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase.HoldsForAllExponentsWithHeads rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase.heads .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have H := EllipticEHeadHasItsMeaning.real hE
  norm_num [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
  obtain ⟨ha, hf, hab⟩ := hc
  let m := -(env "b" * (env "a")⁻¹)
  let θ := fun v : ℝ => env "e" + env "f" * v
  have hm : 1 < m := by
    dsimp [m]; rw [← neg_mul, ← div_eq_mul_inv, lt_div_iff₀ ha]; linarith
  have hrad (v : ℝ) : env "a" + env "b" * Real.sin (θ v) ^ 2 = env "a" * (1 - m * Real.sin (θ v) ^ 2) := by
    dsimp [m]; field_simp; ring
  have hpos : ∀ᶠ v in 𝓝 t, 0 ≤ 1 - m * Real.sin (θ v) ^ 2 := by
    filter_upwards [hF] with v hv
    real_defined [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two,
      intValue?_eq_some_iff] at hv
    change 0 ≤ env "a" + env "b" * Real.sin (θ v) ^ 2 at hv
    rw [hrad] at hv
    exact nonneg_of_mul_nonneg_right hv ha
  have hchart : ∀ᶠ v in 𝓝 t, Real.cos (θ v) ≠ 0 ∧ RealEllipticDomain (Real.arctan (Real.tan (θ v))) m :=
    (eventually_eventually_nhds.2 hpos).mono fun v hv => foldedSineRadicand hm hf hv
  have ht := hchart.self_of_nhds.1
  constructor
  · filter_upwards [hchart] with v hv
    have hpd : RealEllipticEDomain (Real.arctan (Real.tan (θ v))) m := .inr hv.2
    have hdom (φ k : ℝ) : E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, k] ↔ RealEllipticEDomain φ k := H.dom φ k
    simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, DefinedWithPowers,
      evalWithPowers, hdom, Real.rpow_neg_one, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      PowerExtension.real, m, θ]
    exact ⟨⟨ha.le, .inr (.inr ⟨hf, -1, by norm_num⟩)⟩,
      ⟨⟨hv.1, .inr (.inr ⟨ha.ne', -1, by norm_num⟩)⟩, hpd⟩⟩
  · have hθ : HasDerivAt θ (env "f") t := by
      simpa [θ] using ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
    have hφ := (foldedSineAmplitude ht).1.comp t hθ
    have hval (φ k : ℝ) : E.head ⟨"rubi1", "EllipticE"⟩ [φ, k] = realEllipticE φ k := H.val φ k
    have hg := (hasDerivAt_realEllipticE (Real.arctan (Real.tan (θ t))) m).comp t hφ
    have he := (hg.const_mul (√(env "a") * (env "f")⁻¹)).congr_deriv
      (show _ = √(env "a" + env "b" * Real.sin (θ t) ^ 2) by
        rw [(foldedSineAmplitude ht).2, hrad, Real.sqrt_mul ha.le]; field_simp)
    simpa [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, evalWithPowers,
      hval, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one, Real.rpow_two, θ, m] using he

set_option linter.unusedSimpArgs false in
/-- The stationary phase and the two moving charts exhaust the real written source. -/
theorem rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted.heads
      [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
    refine ⟨E, ellipticPathSample, 0, hE, ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, ellipticPathSample, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · filter_upwards [eventually_pos_quadratic_sine] with v hv
      real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample,
        Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        Real.rpow_two, intValue?_eq_some_iff]
      linarith
  · intro E hE env t h
    have ha := h.1
    real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAsPrinted, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ha
    by_cases hf : env "f" = 0
    · refine ⟨rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope, by simp, ?_, h.2⟩
      real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormAtZeroSlope, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, hf, ha]
    by_cases hb : env "a" + env "b" < 0
    · refine ⟨rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, by simp, ?_, h.2⟩
      real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormWithFoldedPhase, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, hf, ha, hb]
    · refine ⟨rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath, by simp, ?_, ?_⟩
      · real_defined [CoverageReading.real, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation, hf, ha]
      · have H := EllipticEHeadHasItsMeaning.real hE
        have hdom (φ k : ℝ) : E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, k] ↔ RealEllipticEDomain φ k := H.dom φ k
        have hm : -(env "b" * (env "a")⁻¹) ≤ 1 := by
          rw [← neg_mul, ← div_eq_mul_inv, div_le_iff₀ ha]; linarith
        filter_upwards [h.2] with x hx
        refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hx, ?_⟩
        simp [rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormOnWrittenPath, rubi04_01_07Rule009SqrtOfQuadraticBinomialInSinClosedFormNondegenerate, CoverageReading.real, DefinedWithPowers, evalWithPowers,
          DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.rpow_neg_one, hdom]
        exact ⟨⟨ha.le, .inr (.inr ⟨hf, -1, by norm_num⟩)⟩, .inr (.inr ⟨ha.ne', -1, by norm_num⟩), Or.inl hm⟩

end OSR.Rubi
