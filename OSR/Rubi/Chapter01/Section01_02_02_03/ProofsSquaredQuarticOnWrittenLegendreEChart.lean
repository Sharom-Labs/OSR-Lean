module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.EllipticQuarticCharts

@[expose] public section

/-! The doubled-arctangent elliptic E formula on precisely its written real chart. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The positive marker is defined exactly on the path domain of the written elliptic head. -/
def squaredQuarticLegendreECut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.int (-1))))])))

/-- The source's quartic must be strictly positive because the result divides by its root. -/
def squaredQuarticLegendreRadicand : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))

/-- The written E formula needs positive root scales and the actual amplitude-path domain. -/
def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart : CalculusRule :=
  { rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate with
    id := "integration.rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:100"
    offCutReal := [squaredQuarticLegendreECut, squaredQuarticLegendreRadicand]
    conditions := [.gt (.var "a") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart.heads : List HeadSemantics := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate.heads

private abbrev chart := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart

private theorem squared_quartic_E_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart,
    rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    squaredQuarticLegendreECut, squaredQuarticLegendreRadicand] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hdF, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hab, hd, hed⟩ := hcs
  have hd0 : d ≠ 0 := by simpa using right_ne_zero_of_mul hed.ne'
  have he0 := left_ne_zero_of_mul hed.ne'
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add, neg_eq_zero] at hab
    exact (mul_ne_zero ha.ne' (pow_ne_zero 2 he0)) hab
  have hq := Real.sqrt_pos.2 hed
  have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  have hl : ∀ᶠ v : ℝ in 𝓝 0, d + e * v ^ 2 ≠ 0 := by
    have h : Continuous fun v : ℝ => d + e * v ^ 2 := by fun_prop
    exact h.continuousAt.eventually_ne (by simpa using hd0)
  refine ⟨0, ?_⟩
  exact ⟨⟨hp.mono fun v hv => hv.le, hl.mono fun v hv => .inl hv⟩,
    ⟨⟨⟨.inl hd0, hed.le⟩, .inl ⟨hc0, hd0⟩⟩,
      (eventually_real_elliptic_domain_two_arctan_at_zero _ _).mono fun _ h => .inr h⟩, hp⟩

theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart.heads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart .real := .of_off_all_cuts_real <| by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨squared_quartic_E_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, chart, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate]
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
  simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true, squaredQuarticLegendreECut, squaredQuarticLegendreRadicand] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  simp only [hA] at hF ho ⊢
  obtain ⟨ha, hab, -, hed⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have d0 : d ≠ 0 := by simpa using right_ne_zero_of_mul hed.ne'
  have e0 := left_ne_zero_of_mul hed.ne'
  have a0 := ha.ne'
  obtain ⟨q, hq, hq2⟩ : ∃ q, 0 < q ∧ √(e * d⁻¹) = q := ⟨_, Real.sqrt_pos.2 hed, rfl⟩
  have hqe : e * d⁻¹ = q ^ 2 := by rw [← hq2, Real.sq_sqrt hed.le]
  have he : e = q ^ 2 * d := by rw [← hqe]; field_simp
  have hq4 : q ^ 4 = c * a⁻¹ := by
    have : d ^ 2 * (c - a * q ^ 4) = 0 := by rw [he] at hab; linear_combination hab
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))]; field_simp
  have ee (v : ℝ) := (hA v).symm.trans (quartic_eq_legendre_form (b := b) ha hq hq4 v)
  have hc : c = a * q ^ 4 := by rw [hq4]; field_simp
  have c0 : c ≠ 0 := by rw [hc]; positivity
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ d + e * v ^ 2 ≠ 0 := by
    filter_upwards [ho.2, h2] with v hv hd
    exact ⟨hv, fun h0 => ne_zero_of_or_pow_neg_one_defined_real hd (pow_ne_zero 2) (by rw [h0]; ring)⟩
  have pA := h.self_of_nhds.1
  have hmm : (2 * c * d + -(b * e)) * (d⁻¹ * (c⁻¹ * 4⁻¹)) = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := by
    rw [he]; field_simp; ring
  simp only [hq2, hmm] at *
  have hdm := ho.1.2
  have hf : ∀ v, 0 < A v → 0 ≤ e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹) ∧
      √(e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹)) = √(A v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => by
      have h5 := sqrt_quartic_mul_inv_one_add_sq_sq (q := q) (t := v) ha hv
      have : e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹) =
          A v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) := by
        rw [he, hc, show d + q ^ 2 * d * v ^ 2 = d * (1 + q ^ 2 * v ^ 2) by ring]
        field_simp
      rwa [this]
  have hs := h.mono fun v hv => (hf v hv.1).1
  refine ⟨by ell_dom h, ?_⟩
  refine (((hasDerivAt_ellipticE_two_mul_arctan ha pA (ee t)).const_mul (c / (√a * q * 2 * e ^ 2))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2, show d + e * v ^ 2 = d * (1 + q ^ 2 * v ^ 2) by rw [he]; ring]
    have := Real.sqrt_pos.2 hv.1
    field_simp
  · rw [he, hc, mul_pow, show d + q ^ 2 * d * t ^ 2 = d * (1 + q ^ 2 * t ^ 2) by ring]
    have q2 := Real.sq_sqrt ha.le
    field_simp
    rw [q2]


/-- The positive central chart persists for the quartic with parameter `5/4`. -/
theorem squared_quartic_E_central_chart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    let env : String → ℝ := fun k => if k = "b" then -3 else if k = "x" then 0 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate,
    definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [squaredQuarticLegendreECut, squaredQuarticLegendreRadicand,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true, PowerExtension.realWithHeads, PowerExtension.real,
    Heads.RealEllipticDomain, Heads.RealEllipticEDomain, Real.one_rpow]

end OSR.Rubi
