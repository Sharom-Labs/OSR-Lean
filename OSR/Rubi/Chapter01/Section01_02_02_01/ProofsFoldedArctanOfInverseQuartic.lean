module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticFoldedArctanQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real elliptic form for the positive-leading, positive-discriminant quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def foldedArctanQuarticResult : Expr :=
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
  .app2 .mul (.pow (.app2 .mul (.app2 .mul (.int 2) q) (.app2 .root a (.int 2))) (.int (-1)))
    (.head ⟨"rubi1", "EllipticF"⟩ (.args [φ, m]))

/-- Folding the amplitude into the principal arctangent keeps the formula real wherever the
positive-leading quartic is positive, including both exterior components. -/
def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm : CalculusRule :=
  { rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.id ++ "PositiveRealForm"
    result := foldedArctanQuarticResult
    conditions := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)] }

def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads : List HeadSemantics :=
  rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticFHeadHasItsMeaning.real hE
  have hv := hf.val
  have hd := hf.dom
  simp [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm,
    rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, foldedArctanQuarticResult,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, ⟨-, hca⟩, ⟨-, hba⟩, a0, b0, c0, ha⟩ := hcs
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
  have deriv := (hasDerivAt_elliptic_folded_arctan_quartic ha hq hm near.self_of_nhds (hfac t)).2.2.1
  refine ⟨?_, ?_⟩
  · have qd : (¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) ∧
          ((∃ n, intValue? (4 : ℝ)⁻¹ = some n ∧ (n < 0 → ¬c = 0 ∧ ¬a = 0)) ∨
            (PowerExtension.realWithHeads E).powDefined (c * a⁻¹) 4⁻¹) := ⟨Or.inl a0, Or.inr hqd⟩
    refine ⟨⟨⟨qd, ha.le⟩, Or.inl ⟨hq.ne', (Real.sqrt_pos.2 ha).ne'⟩⟩,
      ⟨⟨qd, bounds.mono fun _ h => Or.inl h.1⟩, qd, Or.inl c0⟩, ?_⟩
    exact bounds.mono fun v h => (hd _ _).mpr (by simpa only [div_eq_mul_inv] using h.2)
  · simp only [show ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m from hv]
    simp only [← div_eq_mul_inv]
    refine (deriv.const_mul ((√a)⁻¹ * (q⁻¹ * 2⁻¹))).congr_deriv ?_
    have hs := (Real.sqrt_pos.2 near.self_of_nhds).ne'
    dsimp only
    field_simp [hs, hq.ne', (Real.sqrt_pos.2 ha).ne']

private def foldedQuarticPositiveSample (s : String) : ℝ := if s = "b" then -3 else 1

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm env 0 := by
  have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + (-3) * v ^ 2 + v ^ 4 := by
    have hc : Continuous (fun v : ℝ => 1 + (-3) * v ^ 2 + v ^ 4) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine ⟨foldedQuarticPositiveSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm,
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, foldedQuarticPositiveSample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
  · filter_upwards [hp] with x hx
    rw [neg_mul] at hx
    norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm,
      rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, foldedQuarticPositiveSample,
      Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

end OSR.Rubi
