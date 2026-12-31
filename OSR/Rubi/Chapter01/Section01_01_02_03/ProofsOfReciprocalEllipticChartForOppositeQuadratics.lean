module

public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsThatOppositeQuadraticRadicalChartsFail
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # The exterior real chart of the complementary quadratic radicals

For a negative second intercept, invert the coordinate and exchange the
quadratics: `(a,b,c,d)` becomes `(d,c,b,a)`. Both transformed intercepts
are positive. The square-root product contributes the reciprocal
Jacobian magnitude, leaving a minus sign in front of the existing
elliptic primitive. This works on both exterior intervals.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ReciprocalEllipticChart
open OppositeQuadraticRadicalCharts (b8 v z add mul root inv neg)


private def exchange (a b c d : ℝ) (s : String) : ℝ :=
  if s = "a" then d else if s = "b" then c else if s = "c" then b else if s = "d" then a else 0

private theorem change_radicands {a b c d x : ℝ} (hx : x ≠ 0) :
    d+c*(x⁻¹)^2 = (c+d*x^2)*(x^2)⁻¹ ∧ b+a*(x⁻¹)^2 = (a+b*x^2)*(x^2)⁻¹ := by
  constructor <;> field_simp [hx] <;> ring

private theorem change_density {a b c d t : ℝ} (ht : t ≠ 0)
    (ha : 0 < a+b*t^2) (hc : 0 < c+d*t^2) :
    -((√(d+c*(t⁻¹)^2) * √(b+a*(t⁻¹)^2))⁻¹ * (-(t^2)⁻¹)) =
      (√(a+b*t^2) * √(c+d*t^2))⁻¹ := by
  obtain ⟨e₁, e₂⟩ := change_radicands (a := a) (b := b) (c := c) (d := d) ht
  rw [e₁, e₂, Real.sqrt_mul hc.le, Real.sqrt_mul ha.le, ← inv_pow, Real.sqrt_sq_eq_abs]
  have hAbs : |t⁻¹| ^ 2 = (t^2)⁻¹ := by rw [sq_abs, inv_pow]
  have hProd : (√(c+d*t^2) * |t⁻¹|) * (√(a+b*t^2) * |t⁻¹|) =
      (√(a+b*t^2) * √(c+d*t^2)) * (t^2)⁻¹ := by rw [← hAbs]; ring
  rw [hProd]
  field_simp [ht, (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hc).ne']

abbrev exteriorTest := Condition.gt (z 0) (v "c")
abbrev y := inv (v "x")
abbrev transformedC := add (v "b") (mul (v "a") (.pow y (z 2)))
abbrev arcsineInput := mul (mul (mul (root (z 2)) (root (v "a"))) y) (inv (root transformedC))
abbrev transformedElliptic := Expr.head ⟨"rubi1", "EllipticF"⟩
  (.args [.app1 .arcsin arcsineInput, mul (z 1) (inv (z 2))])
abbrev transformedResult := mul (mul (neg (inv (root (mul (v "d") (v "a"))))) (inv (root (z 2)))) transformedElliptic

end ReciprocalEllipticChart

open ReciprocalEllipticChart OppositeQuadraticRadicalCharts

/-- Use the existing elliptic form in the reciprocal coordinate. Preserve
all printed selectors. The added sign test chooses the complementary chart. -/
def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart : CalculusRule :=
  { rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten with
    id := b8.id ++ "ByReciprocalChart", conditions := exteriorTest :: rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.conditions,
    result := transformedResult}

noncomputable def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart.heads : List HeadSemantics := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads

namespace ReciprocalEllipticChart

private theorem exterior_holds : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart.heads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart .real := by
  let interior := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_real
  refine ⟨interior.1, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  have hcoeff : c < 0 ∧ b*c+a*d = 0 ∧ 0 < a ∧ 0 < d := by
    simpa [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, exteriorTest, OppositeQuadraticRadicalCharts.balance, v, z, mul, add,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, a, b, c, d] using hcs
  obtain ⟨hc, hbal, ha, hd⟩ := hcoeff
  have hb : 0 < b := by
    by_contra! hb
    linarith [mul_nonneg_of_nonpos_of_nonpos hb hc.le, mul_pos ha hd]
  have hsource : ∀ᶠ s : ℝ in 𝓝 t, 0 < a+b*s^2 ∧ 0 < c+d*s^2 := by
    filter_upwards [hF] with s hs
    have h := hs.2.2.2
    simp only [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm, evalWithPowers, Function.update_self, Function.update_of_ne,
      String.reduceEq, Int.cast_one, Int.cast_ofNat, K.pow_two, intValue?_two_real, Expr.closed, intValue?_neg_one_real, Int.cast_neg,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at h
    have hn := ne_zero_of_or_pow_neg_one_defined_real h (fun h => by
      obtain ⟨n, hEq, hneg⟩ := h.2
      cases Option.some.inj hEq
      exact hneg (by norm_num))
    simp only [Function.update, String.reduceEq, ite_false] at hn
    exact ⟨pos_of_sqrt_ne (left_ne_zero_of_mul hn), pos_of_sqrt_ne (right_ne_zero_of_mul hn)⟩
  obtain ⟨pA, pC⟩ := hsource.self_of_nhds
  have ht : t ≠ 0 := by intro h; rw [h] at pC; simp at pC; linarith
  let σ := exchange a b c d
  have hσ : ∀ e ∈ (rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate).conditions, ConditionHoldsWithPowers I P σ e := by
    have hbal' : c*b+d*a = 0 := by linear_combination hbal
    simp [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, σ, exchange, I, P, hbal', hd, hc.ne, hb, hb.ne', ha.le,
      (Real.sqrt_pos.2 ha).ne', ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real]
  obtain ⟨e₁, e₂⟩ := change_radicands (a := a) (b := b) (c := c) (d := d) ht
  have pA' : 0 < d+c*(t⁻¹)^2 := by rw [e₁]; exact mul_pos pC (inv_pos.2 (sq_pos_of_ne_zero ht))
  have pC' : 0 < b+a*(t⁻¹)^2 := by rw [e₂]; exact mul_pos pA (inv_pos.2 (sq_pos_of_ne_zero ht))
  have ha' : ∀ᶠ s : ℝ in 𝓝 t⁻¹, 0 < d+c*s^2 :=
    (show ContinuousAt (fun s : ℝ => d+c*s^2) t⁻¹ by fun_prop).eventually (lt_mem_nhds pA')
  have hc' : ∀ᶠ s : ℝ in 𝓝 t⁻¹, 0 < b+a*s^2 :=
    (show ContinuousAt (fun s : ℝ => b+a*s^2) t⁻¹ by fun_prop).eventually (lt_mem_nhds pC')
  have hF' : ∀ᶠ s : ℝ in 𝓝 t⁻¹, DefinedWithPowers I P (Function.update σ "x" s) rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.body := by
    filter_upwards [ha', hc'] with s hs₁ hs₂
    simp [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, σ, exchange, I, P, DefinedWithPowers, evalWithPowers, Function.update,
      Expr.closed, K.pow_two, intValue?_two_real, intValue?_neg_one_real, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, hs₁.le, hs₂.le, (Real.sqrt_pos.2 hs₁).ne', (Real.sqrt_pos.2 hs₂).ne']
  obtain ⟨hG', hD'⟩ := interior.2 E hE σ hσ t⁻¹ hF'
  have hInv := hasDerivAt_inv ht
  have hDomain := hInv.continuousAt.eventually hG'
  refine ⟨?_, ?_⟩
  · filter_upwards [hDomain, hsource] with s hs hp
    have hs₀ : s ≠ 0 := by intro h; rw [h] at hp; simp at hp; linarith [hp.2]
    simpa [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart,
      rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm, transformedResult, transformedElliptic, arcsineInput, transformedC,
      y, root, neg, inv, add, mul, z, v, σ, exchange, a, b, c, d, I, P, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, Expr.closed,
      K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, hs₀, (Real.sqrt_pos.2 (mul_pos hd ha)).ne', (mul_pos hd ha).le, (mul_pos hd ha).ne',
      (show 0 ≤ 2 * d * a by positivity), ha.le, (show env "a" ≠ 0 from ha.ne'),
      (show √(env "d") ≠ 0 from (Real.sqrt_pos.2 hd).ne')] using hs
  · have hEq : -(evalWithPowers I P (Function.update σ "x" t⁻¹) rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.body * (-(t^2)⁻¹)) =
        evalWithPowers I P (Function.update env "x" t) rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart.body := by
      simpa [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart, σ, exchange, a, b, c, d, I, P, evalWithPowers,
        Function.update, K.pow_two, K.pow_neg_one, intValue?_two_real, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real] using change_density ht pA pC
    have h := ((hD'.comp t hInv).neg).congr_deriv hEq
    simpa [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart,
      rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm, transformedResult, transformedElliptic, arcsineInput, transformedC,
      y, root, neg, inv, add, mul, z, v, σ, exchange, a, b, c, d, I, P, evalWithPowers,
      evalArgumentsWithPowers, Function.update, K.pow_two, K.pow_neg_one, intValue?_two_real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, mul_assoc, Pi.neg_def, Function.comp_def] using h

/-- The balance and the printed positive scales exclude a third, zero-intercept chart.
The positive chart also supplies the original proof's nonzero coefficient tests. -/
theorem original_charts {a b c d : ℝ} (h : b*c+a*d = 0) (ha : 0 < a) (hd : 0 < d) :
    (0 < c ∧ b ≠ 0) ∨ c < 0 := by
  have had := (mul_pos ha hd).ne'
  have hc : c ≠ 0 := by intro e; exact had (by simpa [e] using h)
  have hb : b ≠ 0 := by intro e; exact had (by simpa [e] using h)
  exact (lt_or_gt_of_ne hc).elim Or.inr (fun pc => Or.inl ⟨pc, hb⟩)

end ReciprocalEllipticChart

open ReciprocalEllipticChart

theorem rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart.heads rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart .real := exterior_holds

/-- The positive-intercept and reciprocal charts cover every point of the written source. -/
theorem rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten.heads
      [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormByReciprocalChart] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
  refine ⟨by simp, ?_, ⟨E, sample8, 1, hE, written8_sample_source E⟩, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hv
      exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    have hcoeff := ht.1
    simp [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormAsWritten, balance, v, z, mul, add, CoverageReading.real,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] at hcoeff
    obtain ⟨hbal, ha, hd⟩ := hcoeff
    rcases original_charts hbal ha hd with ⟨hc, hb⟩ | hc
    · refine ⟨_, List.mem_cons_self, ?_, ht.2⟩
      simp [rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate, CoverageReading.real, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, intValue?_two_real, hbal, ha, hd.le, (Real.sqrt_pos.2 hd).ne', hc, hc.ne', hb]
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_, ht.2⟩
      intro cond hcond
      rcases List.mem_cons.1 hcond with rfl | hcond
      · simpa [exteriorTest, v, z, CoverageReading.real, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hc
      · exact ht.1 cond hcond

end OSR.Rubi
