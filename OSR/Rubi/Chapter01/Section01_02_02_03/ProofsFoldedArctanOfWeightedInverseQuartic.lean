module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticFoldedWeightedQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic form for the positive-leading, positive-discriminant quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def foldedArctanWeightedQuarticResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let q := Expr.pow (.app2 .mul c (.pow a (.int (-1)))) (.pow (.int 4) (.int (-1)))
  let y := Expr.app2 .mul q x
  let φ := Expr.app1 .arctan (.app2 .mul (.app2 .mul (.int 2) y)
    (.pow (.app2 .sub (.int 1) (.pow y (.int 2))) (.int (-1))))
  let m := Expr.app2 .add (.pow (.int 2) (.int (-1))) (.app2 .mul
    (.app2 .mul (.app2 .mul (.int (-1)) b) (.pow q (.int 2)))
    (.pow (.app2 .mul (.int 4) c) (.int (-1))))
  let d := Expr.var "d"
  let U := Expr.app2 .add (.int 1) (.pow y (.int 2))
  let A := Expr.app2 .add (.app2 .add a (.app2 .mul b (.pow x (.int 2)))) (.app2 .mul c (.pow x (.int 4)))
  let k := Expr.app2 .mul d (.pow (.app2 .mul q (.app2 .root a (.int 2))) (.int (-1)))
  let P := Expr.app2 .mul d (.app2 .mul (.app2 .mul x (.app2 .root A (.int 2)))
    (.pow (.app2 .mul a U) (.int (-1))))
  .app2 .sub (.app2 .mul k (.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, m]))) P

/-- Folding the amplitude into the principal arctangent keeps the formula real wherever the
positive-leading quartic is positive, including both exterior components. -/
def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm : CalculusRule :=
  { rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "PositiveRealForm"
    result := foldedArctanWeightedQuarticResult
    conditions := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)] }

def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads : List HeadSemantics :=
  rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads
      rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticEHeadHasItsMeaning.real hE
  have hv := hf.val
  have hd := hf.dom
  simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm,
    rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, foldedArctanWeightedQuarticResult,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, ⟨-, hca⟩, ⟨-, hba⟩, d0, e0, a0, b0, c0, ⟨-, hw⟩, ha⟩ := hcs
  have hb : b < 0 := by
    have hh := mul_neg_of_neg_of_pos hba ha
    rwa [inv_mul_cancel_right₀ a0] at hh
  have near : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 + c * v ^ 4 :=
    hF.2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hca
  simp only [hqe] at *
  have hc : c = a * q ^ 4 := by rw [hq4]; field_simp
  obtain ⟨hm, hfac⟩ := positive_quartic_folded_parameters ha hb hq hc (by linarith : 0 < b ^ 2 - 4 * a * c)
  have bounds := near.mono fun v hp =>
    let d := hasDerivAt_elliptic_folded_arctan_quartic ha hq hm hp (hfac v)
    And.intro d.1 d.2.1
  have deriv := hasDerivAt_elliptic_folded_arctan_weighted_quartic (d := d) ha hq hm hc near.self_of_nhds (hfac t)
  refine ⟨?_, ?_⟩
  · have qd : (¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧
          ((∃ n, intValue? (4 : ℝ)⁻¹ = some n ∧ (n < 0 → ¬c = 0 ∧ ¬a = 0)) ∨
            (PowerExtension.realWithHeads E).powDefined (c * a⁻¹) 4⁻¹) := ⟨Or.inl a0, Or.inr hqd⟩
    refine ⟨⟨⟨⟨qd, ha.le⟩, Or.inl ⟨hq.ne', (Real.sqrt_pos.2 ha).ne'⟩⟩,
      ⟨⟨qd, bounds.mono fun _ h => Or.inl h.1⟩, qd, Or.inl c0⟩, ?_⟩,
      hF.1, qd, Filter.Eventually.of_forall fun v => Or.inl ⟨a0, by positivity⟩⟩
    exact bounds.mono fun v h => (hd _ _).mpr (Or.inr (by simpa only [div_eq_mul_inv] using h.2))
  · simp only [show ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m from hv]
    have he : e = -(d * q ^ 2) := eq_neg_of_add_eq_zero_left hw
    rw [he]
    refine (show HasDerivAt _ (d * (1 - (q * t) ^ 2) / √(a + b * t ^ 2 + c * t ^ 4)) t by
      simpa only [div_eq_mul_inv, mul_inv, mul_comm q⁻¹, mul_comm a⁻¹] using deriv).congr_deriv ?_
    rw [div_eq_mul_inv]
    ring

private def positiveWeightedQuarticSample (s : String) : ℝ := if s = "b" then -3 else if s = "e" then -1 else 1

private theorem positive_weighted_quartic_sample_body (E : HeadInterpretation ℝ) :
    ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update positiveWeightedQuarticSample "x" v) rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
  have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + (-3) * v ^ 2 + v ^ 4 := by
    have hc : Continuous (fun v : ℝ => 1 + (-3) * v ^ 2 + v ^ 4) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have K := PowerDerivativeLaws.realWithHeads E
  filter_upwards [hp] with x hx
  rw [neg_mul] at hx
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, positiveWeightedQuarticSample, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, pow_four_real,
    pow_four_defined_iff_true, intValue?_two_real, intValue?_neg_one_real, hx.le, (Real.sqrt_pos.2 hx).ne']

private theorem positive_weighted_quartic_sample_conditions (E : HeadInterpretation ℝ) :
    ∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) positiveWeightedQuarticSample c := by
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) (show (0 : ℝ) < 1 by norm_num)
  have hq1 : q = 1 := by nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg (q - 1)]
  have hd : (PowerExtension.realWithHeads E).powDefined 1 (1 / 4) := by rwa [one_div]
  have he : (PowerExtension.realWithHeads E).pow 1 (1 / 4) = 1 := by rw [one_div, hqe, hq1]
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, positiveWeightedQuarticSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real,
    hd, he]

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm_applies_real (E : HeadInterpretation ℝ) :
    ∃ env : String → ℝ, (∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormPositiveRealForm.body :=
  ⟨positiveWeightedQuarticSample, positive_weighted_quartic_sample_conditions E, positive_weighted_quartic_sample_body E⟩

end OSR.Rubi
