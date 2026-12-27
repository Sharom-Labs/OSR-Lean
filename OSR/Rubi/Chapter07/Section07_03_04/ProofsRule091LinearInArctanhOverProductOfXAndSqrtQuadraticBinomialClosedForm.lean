module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules023To092
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.SqrtRatio
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ArctanhLogarithm
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SqrtRatioCut

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md)

`(a + b arctanh(c x))/(x √(d + e x²))` where `√(1 - c x)/√(1 + c x)` is off the cut of `PolyLog[2, y]`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- `√(d + e x²) = √d √(1 - c x) √(1 + c x)` near `t`, with all of them defined and not zero. -/
def Section07_03_04.SqrtQuadraticSplitsNear (I : FieldInterpretation 𝕜) (c d e t : 𝕜) : Prop :=
  (I.rootDefined d 2 ∧ I.root d 2 ≠ 0) ∧ (∀ᶠ v in 𝓝 t, OffRootCuts I (-c * v)) ∧
    I.root (d + e * t ^ 2) 2 = I.root d 2 * (I.root (1 + -c * t) 2 * I.root (1 + -(-c * t)) 2)

/-- RUBI 7.3.1 #103 at a point near which `arctanh y` and `Li₂(y)` are off their cuts. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis DLis)
    {env : String → 𝕜} {t : 𝕜} (hc : env "c" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body)
    (hs : Section07_03_04.SqrtQuadraticSplitsNear I (env "c") (env "d") (env "e") t)
    (h7 : ∀ᶠ v in 𝓝 t, ArctanhDefinedAtSqrtRatio I Lis DLis (-env "c" * v)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body) t := by
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := hs
  simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, K.pow_neg_one,
    K.pow_two] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hA, hr, hq0⟩ := hF
  have hx0 : t ≠ 0 := hq0.self_of_nhds.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
  have key : ∀ v, I.root (1 + -(c * v)) 2 * (I.root (1 + c * v) 2)⁻¹ =
      sqrtRatio I (-c * v) := fun v => by simp [sqrtRatio]
  have h1 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(c * v)) 2 :=
    ho.mono fun _ h => by simpa using h.1.1
  have h2 : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + c * v) 2 := ho.mono fun _ h => by simpa using h.2.1
  have h3 : ∀ᶠ v in 𝓝 t, ¬I.root (1 + c * v) 2 = 0 ∨ P.powDefined (I.root (1 + c * v) 2) (-1) :=
    ho.mono fun _ h => .inl (by simpa using h.2.2)
  simp only [key] at *
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2.1
  have hk : ¬I.root d 2 = 0 ∨ P.powDefined (I.root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := ArctanhDefinedAtSqrtRatio.hasDerivAt_arctanh_and_polylog_sqrtRatio pl ic two_ne_zero ho.self_of_nhds h7.self_of_nhds
    (mul_ne_zero (neg_ne_zero.2 hc) hx0)
  have H3 := (hasDerivAt_arctanh_const_mul ic hA.self_of_nhds).2.congr_deriv (g' := c * (1 - (-c * t) ^ 2)⁻¹) (by
    rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (-c * t) ^ 2) by ring, inv_neg]; ring)
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * (I.root d 2)⁻¹))).fun_add
    (H2.const_mul (b * (I.root d 2)⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv (I.root d 2)]
  ring

/-- RUBI 7.3.1 #103 over ℂ, off the segment where `PolyLog[2, y]` has no value. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand_away_from_log_cut {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.offCutComplex,
      evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.result)
        (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body) t := by
  have K := (InterpretationLaws.complex_away_from_log_cut E).pow
  have pl := PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads]))
  have hF' := hF
  simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF' hcut
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨-, hr, hq0⟩ := hF'
  have hs := (SqrtRatioDerivativeLaws.complex_away_from_log_cut E pl).near (κ := -env "c") (p := -1) K hd
    (by linear_combination he) hr (hq0.mono fun v h =>
      .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)))
  refine rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) pl hc hF hs ?_
  filter_upwards [hs.2.1, hcut, hq0] with v g1 g2 g3
  refine arctanhDefinedAtSqrtRatio_complexAwayFromLogCut pl g1 (by simpa using g2) (mul_ne_zero (neg_ne_zero.2 hc) ?_)
  exact g3.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)

/-- Over ℝ the rule keeps an interval: with a point `t` it keeps `t` or `-t`. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
    rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.offCutReal := by
  rintro env hcs ⟨t, ht⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm])
  have hneg : ∀ v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body → v ≠ 0 ∧
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" (-v))
          rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body := fun v hv => by
    simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one] at hv ⊢
    obtain ⟨h1, h2, h3⟩ := hv
    have h4 : v ≠ 0 ∧ _ := h3.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
    have h5 : -1 < env "c" * v ∧ env "c" * v < 1 := h1
    refine ⟨h4.1, ?_, h2, .inl h4⟩
    exact show -1 < -(env "c" * v) ∧ -(env "c" * v) < 1 by constructor <;> linarith [h5.1, h5.2]
  have h0 := (hneg t ht.self_of_nhds).1
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < env "c" * s ∧ ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body := by
    rcases (mul_ne_zero hc h0).lt_or_gt with h | h
    · refine ⟨-t, by linarith, ?_⟩
      exact ((continuous_neg.tendsto (-t)).eventually (by simpa using ht)).mono fun v hv => by
        simpa using (hneg _ hv).2
    · exact ⟨t, h, ht⟩
  refine ⟨s, ?_⟩
  filter_upwards [hs, (continuous_const.mul continuous_id).continuousAt.eventually
    (lt_mem_nhds hs0)] with v hv hv0
  exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv, by simpa [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, DefinedWithPowers, evalWithPowers] using hv0⟩

/-- The rule over ℝ for the integrand on `c x > 0`. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.conditions
      (undefinedOnBranchCutsOf rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.body rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.offCutReal) rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.result := by
  have K := PowerDerivativeLaws.realWithHeads E
  have pl := PolyLogDerivativeLaws.real hE
  refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm])
  have hx : ∀ᶠ v in 𝓝 t, 0 < env "c" * v := hF.mono fun v hv => by
    simpa [evalWithPowers] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  have hF1 := hF.mono fun v hv => hv.1
  have hF2 := hF1
  simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF2
  obtain ⟨he, hd, -, -, -⟩ := hcs
  have hd : 0 < env "d" := hd
  have h1 : ∀ᶠ v in 𝓝 t, -1 < env "c" * v ∧ env "c" * v < 1 := hF2.1
  have h2 : ∀ r : ℝ, 0 < r → (FieldInterpretation.real.withHeadInterpretation E).rootDefined r 2 ∧
      (FieldInterpretation.real.withHeadInterpretation E).root r 2 ≠ 0 := fun r hr =>
    ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), hr.le⟩, (Real.sqrt_pos.2 hr).ne'⟩
  have ho : ∀ᶠ v in 𝓝 t, OffRootCuts (FieldInterpretation.real.withHeadInterpretation E) (-env "c" * v) :=
    h1.mono fun v h => ⟨h2 _ (by linarith [h.2]), h2 _ (by linarith [h.1])⟩
  refine rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand K (inverseFunctionDerivativeLaws_realWithHeads E) pl hc hF1 ⟨h2 _ hd, ho, ?_⟩ ?_
  · have h := h1.self_of_nhds
    change √(env "d" + env "e" * t ^ 2) = √(env "d") * (√(1 + -env "c" * t) * √(1 + -(-env "c" * t)))
    rw [← Real.sqrt_mul (by linarith [h.2]), ← Real.sqrt_mul hd.le]
    congr 1
    linear_combination t ^ 2 * he
  · filter_upwards [h1, hx] with v g1 g2
    have p1 : 0 < √(1 + -env "c" * v) := Real.sqrt_pos.2 (by linarith [g1.2])
    have p2 : 0 < √(1 + -(-env "c" * v)) := Real.sqrt_pos.2 (by linarith [g1.1])
    have p3 : √(1 + -env "c" * v) < √(1 + -(-env "c" * v)) :=
      Real.sqrt_lt_sqrt (by linarith [g1.2]) (by linarith)
    have y0 : 0 < sqrtRatio (FieldInterpretation.real.withHeadInterpretation E) (-env "c" * v) := mul_pos p1 (inv_pos.2 p2)
    have y1 : sqrtRatio (FieldInterpretation.real.withHeadInterpretation E) (-env "c" * v) < 1 := by
      change √(1 + -env "c" * v) * (√(1 + -(-env "c" * v)))⁻¹ < 1
      rwa [← div_eq_mul_inv, div_lt_one p2]
    unfold ArctanhDefinedAtSqrtRatio
    generalize sqrtRatio (FieldInterpretation.real.withHeadInterpretation E) (-env "c" * v) = y at y0 y1
    have m0 : y ∈ {x : ℝ | x < 1} := y1
    have m1 : -y ∈ {x : ℝ | x < 1} := show -y < 1 by linarith
    have m2 : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh y := show -1 < y ∧ y < 1 from ⟨by linarith, y1⟩
    refine ⟨m2, m1, m0, ?_⟩
    rw [pl.one _ m1, pl.one _ m0, Section07_03_02.arctanh_eq_half_real_log_sub_log E y m2]
    change -Real.log _ - -Real.log _ = _
    rw [sub_neg_eq_add]
    ring

/-- RUBI 7.3.1 #103 over ℝ, where `c x > 0`. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog],
    fun E hE => ⟨rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_branch_cuts_cover_real E, rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_real_with_heads_aux hE⟩⟩

/-- RUBI 7.3.1 #103, over ℂ off the segment where `PolyLog[2, y]` has no value. -/
theorem rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm.heads, Heads.polyLog])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
      simp [rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨-, -, hq0⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hq0.mono fun v h =>
        h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      subst he
      exact ⟨hx0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hc, h],
        (hasNonzeroDerivativeNear_one_add_mul_inv one_ne_zero hc hx0).congr fun v => by
          simp [evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one]⟩)
    fun _ hE env hcs t hF hcut => rubi07_03_04Rule091LinearInArctanhOverProductOfXAndSqrtQuadraticBinomialClosedForm_result_hasDerivAt_integrand_away_from_log_cut hE env hcs t hF hcut

end

end OSR.Rubi
