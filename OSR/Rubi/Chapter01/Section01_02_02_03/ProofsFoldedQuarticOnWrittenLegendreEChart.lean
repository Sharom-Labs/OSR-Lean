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

/-! The doubled-arctangent elliptic E formula on precisely its written real chart. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The positive marker is defined exactly on the path domain of the written elliptic head. -/
def foldedQuarticLegendreECut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))])))

/-- The written E formula needs positive root scales and the actual amplitude-path domain. -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart : CalculusRule :=
  { rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate with
    id := "integration.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85"
    offCutReal := [foldedQuarticLegendreECut]
    conditions := [.gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
      .gt (.var "a") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads : List HeadSemantics := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

private abbrev chart := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart

private theorem folded_quartic_E_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart,
    rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, List.mem_singleton, forall_eq, foldedQuarticLegendreECut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hdF, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨-, hc⟩, ha, -⟩ := hcs
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hc
  have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  refine ⟨0, ?_⟩
  rw [hqe]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hc.ne'
  exact ⟨⟨hp.mono fun v hv => hv.le, hp.mono fun v hv => .inl (Real.sqrt_pos.2 hv).ne'⟩,
    ⟨⟨.inl ha.ne', .inr hqd⟩, .inl hc0⟩, (eventually_real_elliptic_domain_two_arctan_at_zero _ _).mono fun _ h => .inr h⟩

theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart .real := .of_off_all_cuts_real <| by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨folded_quartic_E_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, chart, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate]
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
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true, foldedQuarticLegendreECut] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, ha, ⟨-, hed⟩⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hba
  simp only [hqe] at *
  have hc' : c = a * q ^ 4 := by rw [hq4]; field_simp
  have hc : 0 < c := by rw [hc']; positivity
  have ee (v : ℝ) := (hA v).symm.trans (quartic_eq_legendre_form (b := b) ha hq hq4 v)
  have hs := h.mono fun v hv => (sqrt_quartic_mul_inv_one_add_sq_sq (q := q) ha hv).1
  have hdm := ho.2
  have he : e = -d * q ^ 2 := by linear_combination hed
  refine ⟨by ell_dom h, ?_⟩
  have dP : HasDerivAt (fun v => 1 + q ^ 2 * v ^ 2) (2 * q ^ 2 * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (q ^ 2)).const_add 1).congr_deriv (by simp; ring)
  have pP : 0 < 1 + q ^ 2 * t ^ 2 := by positivity
  refine ((((((hasDerivAt_id' t).fun_mul (dA.sqrt pA.ne')).fun_mul
      (dP.fun_inv pP.ne')).const_mul (-(d * a⁻¹))).fun_add
    ((hasDerivAt_ellipticE_two_mul_arctan ha pA (ee t)).const_mul (d * (√a * q)⁻¹))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(sqrt_quartic_mul_inv_one_add_sq_sq ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · have q1 := Real.sq_sqrt pA.le
    have q2 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 pA
    have s0 := Real.sqrt_pos.2 ha
    rw [he]
    generalize √(A t) = X at *
    generalize √a = s at *
    rw [← q2, mul_pow]
    field_simp
    rw [q1, ← hA, hc', q2]
    ring



/-- The positive central chart persists for the quartic with parameter `5/4`. -/
theorem folded_quartic_E_central_chart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    let env : String → ℝ := fun k => if k = "b" then -3 else if k = "e" then -1 else if k = "x" then 0 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp only [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate,
    definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [foldedQuarticLegendreECut,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true, PowerExtension.realWithHeads, PowerExtension.real,
    Heads.RealEllipticDomain, Heads.RealEllipticEDomain, Real.one_rpow]

end OSR.Rubi
