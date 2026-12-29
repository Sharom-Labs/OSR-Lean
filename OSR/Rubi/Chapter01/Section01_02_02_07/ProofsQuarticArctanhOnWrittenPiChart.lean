module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
public import OSR.Toolkit.EllipticQuarticCharts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! The Arctanh plus elliptic Pi formula on its literal real chart. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep only the literal constant scales and the written domains. -/
def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart : CalculusRule := { rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
  offCutReal := [quarticEllipticPiCut, quarticArtanhCut]
  conditions := [.ne (.var "A") (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0),
    .gt (.var "a") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1)))))] }

noncomputable def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart.heads : List HeadSemantics := rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate.heads

private abbrev chart := rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart

private theorem real_quartic_pi_leaves_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ Heads.RealEllipticPiDomain n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart,
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    quarticEllipticPiCut, quarticArtanhCut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A0, d0, e0, ha, -, ⟨-, hBA⟩, -⟩ := hcs
  have B0 : B ≠ 0 := left_ne_zero_of_mul hBA.ne'
  have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  have hD : ∀ᶠ v : ℝ in 𝓝 0, d + e * v ^ 2 ≠ 0 := by
    have h : Continuous fun v : ℝ => d + e * v ^ 2 := by fun_prop
    exact h.continuousAt.eventually_ne (by simpa using d0)
  have hP := eventually_real_ellipticPi_domain_two_arctan_at_zero √(B * A⁻¹)
    (-((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))))
    (2⁻¹ + -(b * ((B * A⁻¹)⁻¹ * (a⁻¹ * 4⁻¹))))
  have hW : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 + (-b + c * d * e⁻¹ + a * e * d⁻¹) * v ^ 2 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 + (-b + c * d * e⁻¹ + a * e * d⁻¹) * v ^ 2 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  refine ⟨0, ⟨hQ.mono fun _ h => h.le, ?_⟩, ?_⟩
  · filter_upwards [hD, hQ] with v hd hq
    exact .inl ⟨hd, (Real.sqrt_pos.2 hq).ne'⟩
  · have hπ := (show ∀ᶠ v : ℝ in 𝓝 0, _ from hP)
    have hB : A * B⁻¹ = (B * A⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
    simp only [hB]
    repeat' apply And.intro
    all_goals first | exact Or.inl A0 | exact Or.inl B0 | exact Or.inl d0 | exact Or.inl e0 |
      exact Or.inl ha.ne' | exact Or.inl ⟨B0, A0⟩ | exact hBA.le | exact hπ | exact hW

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart.heads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨real_quartic_pi_leaves_point E hE, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, chart, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate]
  intro env hcs t hFt
  have ht := hFt.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
  have hF := ht.mono fun _ h => h.1
  have ho := ht.mono fun _ h => h.2
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, quarticEllipticPiCut, quarticArtanhCut, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ho ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show G = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨A0, d0, e0, ha, hAB, ⟨-, hBA⟩, hKp⟩ := hcs
  have a0 := ha.ne'
  have B0 : B ≠ 0 := left_ne_zero_of_mul hBA.ne'
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have c0 : c ≠ 0 := hcq ▸ (by positivity : a * q ^ 4 ≠ 0)
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have ee := quartic_eq_legendre_form (b := b) ha hq hq4
  replace ee : ∀ v, G v = _ := fun v => (hG v).symm.trans (ee v)
  have hem : ∀ x : ℝ, x = 2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹))) →
      x = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := fun x h => by rw [h, hcq]; field_simp
  have hG' := hG
  simp only [← hem _ rfl] at ee
  have hK1 : 0 < b + -(c * d * e⁻¹) + -(a * e * d⁻¹) := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(b + -(c * d * e⁻¹) + -(a * e * d⁻¹)) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = b + -(c * d * e⁻¹) + -(a * e * d⁻¹) := by rw [← hKK, Real.sq_sqrt hK1.le]
  have hf : ∀ v, 0 < G v → 0 ≤ G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => sqrt_quartic_mul_inv_one_add_sq_sq (q := q) (t := v) ha hv
  simp only [hqq, hKK] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) (2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹)))) :=
    by simpa only [← hq2, mul_inv_rev, inv_inv] using ho.1.2
  have hArt : ∀ᶠ v in 𝓝 t, -1 < K * v * (√(G v))⁻¹ ∧ K * v * (√(G v))⁻¹ < 1 := by
    filter_upwards [h, ho.2.2] with v hv hc
    have hW : 0 < G v + -K ^ 2 * v ^ 2 := by
      rw [← hG, hK]
      convert hc using 1; ring
    have h1 : 1 - (K * v * (√(G v))⁻¹) ^ 2 = (G v + -K ^ 2 * v ^ 2) / G v := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hv.1.le]; simp only [div_eq_mul_inv, add_mul, mul_inv_cancel₀ hv.1.ne']; ring
    have h2 : 0 < 1 - (K * v * (√(G v))⁻¹) ^ 2 := by rw [h1]; exact div_pos hW hv.1
    exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))
  refine ⟨by ell_dom (hs.and hArt), ?_⟩
  refine ((hasDerivAt_arctanh_add_ellipticPi_quartic_on_domain (b := b) ha hq hcq d0 e0 hdm.self_of_nhds
    hG h.self_of_nhds.1 hK0 hK (ee t) A hArt.self_of_nhds).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.artanh (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    ring
  · rw [hB]; ring

/-- The written chart has a neighborhood at zero even with parameter greater than one. -/
theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart_instance (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart.heads) :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "b" then -(9 / 4) else if k = "e" then -2 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ Heads.RealEllipticPiDomain n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).2
  simp only [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormOnWrittenPiChart, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate, definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [quarticEllipticPiCut, quarticArtanhCut, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hd, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true, PowerExtension.realWithHeads,
    PowerExtension.real, Heads.RealEllipticPiDomain, Heads.RealEllipticDomain, Real.pi_pos]

end OSR.Rubi
