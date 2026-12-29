module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.EllipticQuarticCharts

@[expose] public section

/-! The doubled-arctangent elliptic F formula on precisely its written real chart. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The positive marker is defined exactly on the path domain of the written elliptic head. -/
def quarticLegendreFCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.int 0) (.head ⟨"rubi1", "EllipticF"⟩ (.args [
    (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))),
    (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))])))

/-- The written F formula needs positive root scales and the actual amplitude-path domain. -/
def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart : CalculusRule :=
  { rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate with
    id := "integration.rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16"
    offCutReal := [quarticLegendreFCut]
    conditions := [.gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
      .gt (.var "a") (.int 0)] }

noncomputable def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads : List HeadSemantics := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

private abbrev chart := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart

private theorem quartic_F_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart,
    rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate, List.mem_singleton, forall_eq, quarticLegendreFCut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hdF, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨-, hc⟩, ha⟩ := hcs
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hc
  have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  refine ⟨0, ?_⟩
  rw [hqe]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hc.ne'
  exact ⟨⟨hp.mono fun v hv => hv.le, hp.mono fun v hv => .inl (Real.sqrt_pos.2 hv).ne'⟩,
    ⟨⟨.inl ha.ne', .inr hqd⟩, .inl hc0⟩, eventually_real_elliptic_domain_two_arctan_at_zero _ _⟩

theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart .real := .of_off_all_cuts_real <| by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ⟨quartic_F_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, chart, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate]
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
  simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true, quarticLegendreFCut] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, ha⟩ := hcs
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := hF.2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hba
  simp only [hqe] at *
  have e (v : ℝ) := (hA v).symm.trans (quartic_eq_legendre_form (b := b) ha hq hq4 v)
  have hs := h.mono fun v hv => (sqrt_quartic_mul_inv_one_add_sq_sq (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arctan (q * v))
      (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) := ho.2
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hba.ne'
  refine ⟨by ell_dom h, ?_⟩
  refine (((hasDerivAt_ellipticF_two_mul_arctan_on_domain ha pA hdm.self_of_nhds (e t)).const_mul (2 * q * √a)⁻¹).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(sqrt_quartic_mul_inv_one_add_sq_sq ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · field_simp


/-- The positive central chart persists for the quartic with parameter `5/4`. -/
theorem quartic_F_central_chart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart.heads) :
    let env : String → ℝ := fun k => if k = "b" then -3 else if k = "x" then 0 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp only [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenLegendreChart, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate,
    definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [quarticLegendreFCut,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true, PowerExtension.realWithHeads, PowerExtension.real,
    Heads.RealEllipticDomain, Heads.RealEllipticEDomain, Real.one_rpow]

end OSR.Rubi
