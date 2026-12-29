module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.EllipticQuarticCharts
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Weighted quartic formulas on the doubled inverse-sine Legendre charts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem weighted_quartic_arcsin_at_origin {a b c d e q m : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ v in 𝓝 (0 : ℝ),
      (0 < a + b * v ^ 2 + c * v ^ 4) ∧ (0 < d + e * v ^ 2) ∧ (-1 ≤ q * v ∧ q * v ≤ 1) ∧
      Heads.RealEllipticDomain (2 * Real.arcsin (q * v)) m := by
  have hA : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
  have hD : Continuous fun v : ℝ => d + e * v ^ 2 := by fun_prop
  have hL : Continuous fun v : ℝ => q * v := by fun_prop
  filter_upwards [hA.continuousAt.eventually_const_lt (show 0 < a + b * (0 : ℝ) ^ 2 + c * (0 : ℝ) ^ 4 by simpa),
    hD.continuousAt.eventually_const_lt (show 0 < d + e * (0 : ℝ) ^ 2 by simpa),
    hL.continuousAt.eventually_const_lt (show -(1 : ℝ) < q * 0 by simp),
    hL.continuousAt.eventually_lt_const (show q * 0 < 1 by simp),
    eventually_real_elliptic_domain_two_arcsin_at_zero q m] with v hA hD h1 h2 hm
  exact ⟨hA, hD, ⟨h1.le, h2.le⟩, hm⟩

/-- The positive marker tests the literal head at its written amplitude and parameter. -/
def weightedQuarticLegendreFCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))

/-- The real formula on the actual Legendre chart, without a bound on its parameter. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart : CalculusRule :=
  { rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate with
    id := "integration.rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45"
    offCutReal := [weightedQuarticLegendreFCut]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .gt (.var "a") (.int 0), .gt (.var "d") (.int 0), .gt (.int 0) (.var "e")] }

noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads : List HeadSemantics := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate.heads

private theorem weighted_F_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.x rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.conditions rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.body rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart,
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, List.mem_singleton, forall_eq, weightedQuarticLegendreFCut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hdom, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨-, ha, hd, he⟩ := hcs
  have hk : 0 < -(e * d⁻¹) := neg_pos.mpr (mul_neg_of_neg_of_pos he (inv_pos.2 hd))
  let q := √(-(e * d⁻¹))
  let m := b * d * (e⁻¹ * (a⁻¹ * 4⁻¹))
  have h := weighted_quartic_arcsin_at_origin (b := b) (c := c) (e := e) (q := q) (m := m) ha hd
  refine ⟨0, ?_⟩
  exact ⟨⟨⟨h.mono fun _ hv => hv.2.1.le, h.mono fun _ hv => hv.1.le⟩,
      h.mono fun _ hv => .inl ⟨(Real.sqrt_pos.2 hv.2.1).ne', (Real.sqrt_pos.2 hv.1).ne'⟩⟩,
    ⟨⟨⟨.inl hd.ne', neg_nonneg.mp hk.le⟩, h.mono fun _ hv => hv.2.2.1.1,
      h.mono fun _ hv => hv.2.2.1.2⟩, .inl ⟨ha.ne', he.ne⟩⟩, h.mono fun _ hv => hv.2.2.2⟩

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart .real := .of_off_all_cuts_real <| by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ⟨weighted_F_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate]
  intro env hcs t hFt
  have ht := hFt.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
  have hF := ht.mono fun _ h => h.1
  have ho := ht.mono fun _ h => h.2
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true, weightedQuarticLegendreFCut] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, he0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < d + e * v ^ 2 := by
    exact h2.mono fun v hv => by
      have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
      exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), pos_of_sqrt_ne (left_ne_zero_of_mul this)⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [sin_two_arcsin_sq hl1.self_of_nhds hl2.self_of_nhds, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdm := ho.2
  refine ⟨by ell_dom h, ?_⟩
  refine ((hasDerivAt_realEllipticF_comp (g := fun v => 2 * Real.arcsin (√k * v)) hdm.self_of_nhds das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA.le]
  have := Real.sqrt_pos.2 (p1 t pD)
  have := Real.sqrt_pos.2 pA
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp

/-- The positive marker tests the literal head at its written amplitude and parameter. -/
def weightedQuarticLegendreECut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))

/-- The real formula on the actual Legendre chart, without a bound on its parameter. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart : CalculusRule :=
  { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate with
    id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
    offCutReal := [weightedQuarticLegendreECut]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
      .gt (.var "a") (.int 0), .gt (.var "d") (.int 0), .gt (.int 0) (.var "e")] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads

private theorem weighted_E_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.x rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.conditions rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.body rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart,
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, List.mem_singleton, forall_eq, weightedQuarticLegendreECut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hdom, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨-, ha, hd, he⟩ := hcs
  have hk : 0 < -(e * d⁻¹) := neg_pos.mpr (mul_neg_of_neg_of_pos he (inv_pos.2 hd))
  let q := √(-(e * d⁻¹))
  let m := b * d * (e⁻¹ * (a⁻¹ * 4⁻¹))
  have h := weighted_quartic_arcsin_at_origin (b := b) (c := c) (e := e) (q := q) (m := m) ha hd
  refine ⟨0, ?_⟩
  exact ⟨⟨h.mono fun _ hv => hv.1.le, h.mono fun _ hv => hv.2.1.le,
      h.mono fun _ hv => .inl (Real.sqrt_pos.2 hv.2.1).ne'⟩,
    ⟨⟨⟨.inl hd.ne', neg_nonneg.mp hk.le⟩, h.mono fun _ hv => hv.2.2.1.1,
      h.mono fun _ hv => hv.2.2.1.2⟩, .inl ⟨ha.ne', he.ne⟩⟩, h.mono fun _ hv => .inr hv.2.2.2⟩

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.heads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart .real := .of_off_all_cuts_real <| by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨weighted_E_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]
  intro env hcs t hFt
  have ht := hFt.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
  have hF := ht.mono fun _ h => h.1
  have ho := ht.mono fun _ h => h.2
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true, weightedQuarticLegendreECut] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, he0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 ≤ A v ∧ 0 < d + e * v ^ 2 := by
    filter_upwards [h1, h2.2] with v hv hD
    exact ⟨hv, pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hD id)⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [sin_two_arcsin_sq hl1.self_of_nhds hl2.self_of_nhds, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdE := ho.2
  refine ⟨by ell_dom h, ?_⟩
  refine ((hasDerivAt_realEllipticE_comp (g := fun v => 2 * Real.arcsin (√k * v)) das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA]
  have := Real.sqrt_pos.2 (p1 t pD)
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp


/-- At `a=d=1, b=-5, c=5, e=-1`, the parameter is `5/4` and the central chart is nonempty. -/
theorem weighted_F_central_chart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    let env : String → ℝ := fun k => if k = "b" then -5 else if k = "c" then 5 else if k = "e" then -1 else if k = "x" then 0 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp only [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [weightedQuarticLegendreFCut, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true, PowerExtension.realWithHeads,
    PowerExtension.real, Heads.RealEllipticDomain, Heads.RealEllipticEDomain]

/-- At `a=d=1, b=-5, c=5, e=-1`, the parameter is `5/4` and the central chart is nonempty. -/
theorem weighted_E_central_chart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    let env : String → ℝ := fun k => if k = "b" then -5 else if k = "c" then 5 else if k = "e" then -1 else if k = "x" then 0 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [weightedQuarticLegendreECut, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true, PowerExtension.realWithHeads,
    PowerExtension.real, Heads.RealEllipticDomain, Heads.RealEllipticEDomain]

end OSR.Rubi
