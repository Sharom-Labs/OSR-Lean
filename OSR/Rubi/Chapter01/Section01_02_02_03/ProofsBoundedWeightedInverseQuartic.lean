module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticBoundedQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic form between the positive roots in `x²` of a negative-leading quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def weightedQuarticDiscriminantRoot : Expr :=
  .app2 .root (.app2 .sub (.pow (.var "b") (.int 2))
    (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))) (.int 2)

def boundedWeightedQuarticResult : Expr :=
  let x := Expr.var "x"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let D := weightedQuarticDiscriminantRoot
  let L := Expr.app2 .mul (.app2 .sub b D) (.pow (.app2 .mul (.int (-2)) c) (.int (-1)))
  let H := Expr.app2 .mul (.app2 .add b D) (.pow (.app2 .mul (.int (-2)) c) (.int (-1)))
  let gap := Expr.app2 .sub H L
  let root := fun e => Expr.app2 .root e (.int 2)
  let K := Expr.app2 .mul (.app2 .mul (.int (-1)) x) (.pow (.app2 .mul (.app1 .abs x)
    (root (.app2 .mul (.app2 .mul (.int (-1)) c) H))) (.int (-1)))
  let φ := Expr.app1 .arcsin (root (.app2 .mul (.app2 .sub H (.pow x (.int 2))) (.pow gap (.int (-1)))))
  let m := Expr.app2 .mul gap (.pow H (.int (-1)))
  let F := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m])
  let E := Expr.head ⟨"rubi1", "EllipticE"⟩ (.args [φ, m])
  .app2 .add (.app2 .mul (.var "d") (.app2 .mul K F)) (.app2 .mul (.var "e") (.app2 .mul (.app2 .mul K H) E))

/-- The arcsine coordinate and the orientation factor cover both bounded components. -/
def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm : CalculusRule :=
  { rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "NegativeRealForm"
    result := boundedWeightedQuarticResult
    conditions := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.int 0) (.var "a")] }

def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads : List HeadSemantics :=
  [Heads.ellipticF, Heads.ellipticE]

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads
      rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm .real := by
  refine ⟨?_, fun E hE env hcs t hF => ?_⟩
  · simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads,
      AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticE]
  have K := PowerDerivativeLaws.realWithHeads E
  have hF' : E.Admits HeadSemantics.real [Heads.ellipticF] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads])
  have hE' : E.Admits HeadSemantics.real [Heads.ellipticE] := fun s h => hE s (by
    simp only [List.mem_singleton] at h; subst s; simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads])
  have hf := EllipticFHeadHasItsMeaning.real hF'
  have he := EllipticEHeadHasItsMeaning.real hE'
  have hve : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m := he.val
  have hde : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m := he.dom
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m := hf.dom
  simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
    rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, boundedWeightedQuarticResult, weightedQuarticDiscriminantRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, hve, hde, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, ⟨-, hca⟩, ⟨-, hba⟩, d0, e0, a0, b0, c0, hw, ha⟩ := hcs
  have hb : 0 < b := by
    have hh := mul_pos_of_neg_of_neg hba ha
    rwa [inv_mul_cancel_right₀ a0] at hh
  have hc : c < 0 := by
    have hh := mul_neg_of_pos_of_neg hca ha
    rwa [inv_mul_cancel_right₀ a0] at hh
  have hΔ' := sub_pos.mpr hΔ
  have hD := Real.sqrt_pos.2 hΔ'
  have hDsq := Real.sq_sqrt hΔ'.le
  generalize √(b ^ 2 - 4 * a * c) = D at *
  obtain ⟨hL, hLH, hfac⟩ := bounded_quartic_parameters ha hb hc hD hDsq
  simp only [show c⁻¹ * (-2 : ℝ)⁻¹ = (-2 * c)⁻¹ by rw [mul_inv, mul_comm], ← div_eq_mul_inv]
  generalize hLe : (b - D) / (-2 * c) = L at *
  generalize hHe : (b + D) / (-2 * c) = H at *
  have hH := hL.trans hLH
  have hC := neg_pos.mpr hc
  have near : ∀ᶠ v in 𝓝 t, L < v ^ 2 ∧ v ^ 2 < H := hF.2.mono fun v hv =>
    bounded_quartic_mem hC hLH ((hfac v) ▸ pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id))
  have bounds := near.mono fun v (h : L < v ^ 2 ∧ v ^ 2 < H) =>
    let d := hasDerivAt_bounded_quartic_elliptic hC hL h.1 h.2
    d.1
  have hL' : -((b - D) * (c⁻¹ / 2)) = L := by rw [← hLe]; field_simp [c0]
  have hH' : -((b + D) * (c⁻¹ / 2)) = H := by rw [← hHe]; field_simp [c0]
  have hS : c * ((b + D) * (c⁻¹ / 2)) = -c * H := by rw [← hH']; ring
  have hm : -(2 * c / (b + D)) = H⁻¹ := by rw [← hHe, inv_div]; ring
  have hgap : 0 < H - L := sub_pos.mpr hLH
  have hLp : (b - D) * (c⁻¹ / 2) = -L := neg_eq_iff_eq_neg.mp hL'
  simp only [hS, hH', hLp, ← sub_eq_add_neg, ← neg_mul, hm, ← div_eq_mul_inv]
  have hparam : -(H - L) * (2 * c / (b + D)) = (H - L) / H := by rw [neg_mul, ← mul_neg, hm, ← div_eq_mul_inv]
  rw [hparam]
  refine ⟨?_, ?_⟩
  · have rd : 4 * a * c ≤ b ^ 2 ∧ (¬c = 0 ∨ (PowerExtension.realWithHeads E).powDefined (-2 * c) (-1)) :=
      ⟨hΔ.le, Or.inl c0⟩
    have hCH := mul_pos hC hH
    have h0 : ∀ᶠ v : ℝ in 𝓝 t, v ≠ 0 := near.mono fun v h hv => by rw [hv, zero_pow (by decide)] at h; linarith [h.1]
    have kdom : ((4 * a * c ≤ b ^ 2 ∧ (¬c = 0 ∨ (PowerExtension.realWithHeads E).powDefined (-2 * c) (-1))) ∧
        0 ≤ -c * H) ∧ ∀ᶠ v in 𝓝 t, ¬v = 0 ∧ ¬√(-c * H) = 0 ∨
          (PowerExtension.realWithHeads E).powDefined (|v| * √(-c * H)) (-1) :=
      ⟨⟨rd, hCH.le⟩, h0.mono fun _ h => Or.inl ⟨h, (Real.sqrt_pos.2 hCH).ne'⟩⟩
    refine ⟨⟨kdom, ?_, bounds⟩, ⟨kdom, rd⟩, ?_, bounds.mono fun _ h => Or.inr h⟩
    all_goals
      refine ⟨?_, ⟨rd, Or.inl ⟨(add_pos hb hD).ne', c0⟩⟩⟩
      refine ⟨⟨⟨rd, Or.inl hgap.ne'⟩, near.mono fun _ h => div_nonneg (sub_nonneg.mpr h.2.le) hgap.le⟩,
        Filter.Eventually.of_forall fun v => by linarith [Real.sqrt_nonneg ((H - v ^ 2) / (H - L))],
        near.mono fun _ h => (div_le_one hgap).2 (by linarith [h.1])⟩
  · have ht := near.self_of_nhds
    rw [hfac]
    have deriv := hasDerivAt_bounded_quartic_elliptic hC hL ht.1 ht.2
    refine (((deriv.2.1.const_mul d).add (deriv.2.2.const_mul e)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, div_eq_mul_inv, mul_inv]
      have hHp : (b + D) * (c⁻¹ * 2⁻¹) = -H := by
        rw [← div_eq_mul_inv]
        exact neg_eq_iff_eq_neg.mp hH'
      rw [hHp]
      ring
    · dsimp only
      rw [div_eq_mul_inv]
      ring

private def negativeWeightedQuarticSample (s : String) : ℝ := if s = "b" then 5 else if s = "d" then 1 else -1

private theorem negative_weighted_quartic_sample_body (E : HeadInterpretation ℝ) :
    ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update negativeWeightedQuarticSample "x" v) rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
  have hp : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + 5 * v ^ 2 + -(v ^ 4) := by
    have hc : Continuous (fun v : ℝ => -1 + 5 * v ^ 2 + -(v ^ 4)) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have K := PowerDerivativeLaws.realWithHeads E
  filter_upwards [hp] with x hx
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, negativeWeightedQuarticSample, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, pow_four_real,
    pow_four_defined_iff_true, intValue?_two_real, intValue?_neg_one_real, hx.le, (Real.sqrt_pos.2 hx).ne']

private theorem negative_weighted_quartic_sample_conditions (E : HeadInterpretation ℝ) :
    ∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) negativeWeightedQuarticSample c := by
  have K := PowerDerivativeLaws.realWithHeads E
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) (show (0 : ℝ) < 1 by norm_num)
  have hq1 : q = 1 := by nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg (q - 1)]
  have hd : (PowerExtension.realWithHeads E).powDefined 1 (1 / 4) := by rwa [one_div]
  have he : (PowerExtension.realWithHeads E).pow 1 (1 / 4) = 1 := by rw [one_div, hqe, hq1]
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm, rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, negativeWeightedQuarticSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real,
    hd, he]

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm_applies_real (E : HeadInterpretation ℝ) :
    ∃ env : String → ℝ, (∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNegativeRealForm.body :=
  ⟨negativeWeightedQuarticSample, negative_weighted_quartic_sample_conditions E, negative_weighted_quartic_sample_body E⟩

/-- At `a = c = e = -1`, `b = 5`, `d = 1`, `x = 2`, the quartic is 3,
but the printed prefactor takes the square root of `-3/25`. -/
theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hcs : ∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) negativeWeightedQuarticSample c := fun c hc =>
    negative_weighted_quartic_sample_conditions E c (List.mem_append_left _ hc)
  have bad := (h.2 E hE negativeWeightedQuarticSample hcs 2 (negative_weighted_quartic_sample_body E)).1.self_of_nhds
  obtain ⟨_, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) (show (0 : ℝ) < 1 by norm_num)
  have hq1 : q = 1 := by nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg (q - 1)]
  have he : (PowerExtension.realWithHeads E).pow 1 (1 / 4) = 1 := by rw [one_div, hqe, hq1]
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, negativeWeightedQuarticSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    K.pow_two, K.pow_neg_one, pow_four_real, pow_four_defined_iff_true, intValue?_two_real, intValue?_neg_one_real, he] at bad

end OSR.Rubi
