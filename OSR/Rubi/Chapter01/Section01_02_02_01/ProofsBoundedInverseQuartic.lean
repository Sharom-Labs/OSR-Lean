module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticBoundedQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic form between the positive roots in `x²` of a negative-leading quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def quarticDiscriminantRoot : Expr :=
  .app2 .root (.app2 .sub (.pow (.var "b") (.int 2))
    (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))) (.int 2)

def boundedQuarticResult : Expr :=
  let x := Expr.var "x"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let D := quarticDiscriminantRoot
  let L := Expr.app2 .mul (.app2 .sub b D) (.pow (.app2 .mul (.int (-2)) c) (.int (-1)))
  let H := Expr.app2 .mul (.app2 .add b D) (.pow (.app2 .mul (.int (-2)) c) (.int (-1)))
  let gap := Expr.app2 .sub H L
  let root := fun e => Expr.app2 .root e (.int 2)
  let K := Expr.app2 .mul (.app2 .mul (.int (-1)) x) (.pow (.app2 .mul (.app1 .abs x)
    (root (.app2 .mul (.app2 .mul (.int (-1)) c) H))) (.int (-1)))
  let φ := Expr.app1 .arcsin (root (.app2 .mul (.app2 .sub H (.pow x (.int 2))) (.pow gap (.int (-1)))))
  .app2 .mul K (.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, .app2 .mul gap (.pow H (.int (-1)))]))

/-- The arcsine coordinate and the orientation factor cover both bounded components. -/
def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm : CalculusRule :=
  { rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.id ++ "NegativeRealForm"
    result := boundedQuarticResult
    conditions := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.int 0) (.var "a")] }

def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads : List HeadSemantics :=
  rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticFHeadHasItsMeaning.real hE
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m := hf.dom
  simp [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
    rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticResult, quarticDiscriminantRoot,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, ⟨-, hca⟩, ⟨-, hba⟩, a0, b0, c0, ha⟩ := hcs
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
    refine ⟨⟨⟨rd, hCH.le⟩, h0.mono fun _ h => Or.inl ⟨h, (Real.sqrt_pos.2 hCH).ne'⟩⟩, ?_⟩
    refine ⟨?_, bounds⟩
    refine ⟨?_, ⟨rd, Or.inl ⟨(add_pos hb hD).ne', c0⟩⟩⟩
    refine ⟨?_, Filter.Eventually.of_forall fun v => by linarith [Real.sqrt_nonneg ((H - v ^ 2) / (H - L))],
      near.mono fun _ h => (div_le_one hgap).2 (by linarith [h.1])⟩
    exact ⟨⟨rd, Or.inl hgap.ne'⟩, near.mono fun _ h => div_nonneg (sub_nonneg.mpr h.2.le) hgap.le⟩
  · have ht := near.self_of_nhds
    rw [hfac]
    simpa only [div_eq_mul_inv, mul_inv, mul_comm (|_|)⁻¹, mul_assoc] using
      (hasDerivAt_bounded_quartic_elliptic hC hL ht.1 ht.2).2.1

private def boundedQuarticSample (s : String) : ℝ := if s = "b" then 3 else -1

private theorem bounded_quartic_sample_near : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 3 * v ^ 2 - v ^ 4 := by
  have hc : Continuous (fun v : ℝ => -1 + 3 * v ^ 2 - v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm env 1 := by
  refine ⟨boundedQuarticSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticSample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
  · filter_upwards [bounded_quartic_sample_near] with x hx
    rw [sub_eq_add_neg] at hx
    norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticSample,
      Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      sub_eq_add_neg, sub_nonneg.mpr hx.le, (Real.sqrt_pos.2 hx).ne']
    linarith

/-- For `a = c = -1`, `b = 3`, `x = 1`, the quartic is positive but the printed prefactor
requires a square root of `-1/4`. -/
theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) boundedQuarticSample c := by
    norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update boundedQuarticSample "x" v)
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [bounded_quartic_sample_near] with x hx
    rw [sub_eq_add_neg] at hx
    norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE boundedQuarticSample hc 1 hF).1.self_of_nhds
  obtain ⟨_, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) (show (0 : ℝ) < 1 by norm_num)
  have hq1 : q = 1 := by nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg (q - 1)]
  have hqe' : (PowerExtension.realWithHeads E).pow 1 (1 / 4) = 1 := by rw [one_div, hqe, hq1]
  norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, boundedQuarticSample,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_real, intValue?_two_real, hqe'] at bad

end OSR.Rubi
