module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsFoldedArctanOfInverseQuartic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticExteriorArcsine
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! A real arcsine coordinate on the exterior components of the inverse quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def exteriorArcsineInverseQuarticResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let root := fun u => Expr.app2 .root u (.int 2)
  let inv := fun u => Expr.pow u (.int (-1))
  let D := root (.app2 .sub (.pow b (.int 2)) (.app2 .mul (.app2 .mul (.int 4) a) c))
  let k := Expr.app2 .mul (inv a) (inv (.int 2))
  let p := Expr.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add b D)) k
  let r := Expr.app2 .mul (.app2 .mul (.int (-1)) (.app2 .sub b D)) k
  let g := Expr.app2 .sub p r
  let w := Expr.app2 .mul (root (.app2 .sub (.app2 .mul p (.pow x (.int 2))) (.int 1)))
    (inv (.app2 .mul (root g) x))
  let m := Expr.app2 .mul g (inv p)
  .app2 .mul (inv (.app2 .mul (root p) (root (.app2 .mul (.int (-1)) a))))
    (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin w, m]))

/-- For negative `a`, the signed exterior arcsine stays real on the whole integrand domain. -/
def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm : CalculusRule :=
  { rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.id ++ "NegativeRealForm"
    result := exteriorArcsineInverseQuarticResult
    conditions := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.int 0) (.var "a")] }

def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads : List HeadSemantics :=
  rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm.heads
      rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticFHeadHasItsMeaning.real hE
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m := hf.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m := hf.dom
  simp [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm,
    rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineInverseQuarticResult,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, pow_four_real,
    pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hΔ, a0, b0, c0, ⟨-, hb⟩, ha⟩ := hcs
  have hΔ' := sub_pos.mpr hΔ
  have hD := Real.sqrt_pos.2 hΔ'
  have hDsq := Real.sq_sqrt hΔ'.le
  simp only [← sub_eq_add_neg] at hb
  generalize √(b ^ 2 - 4 * a * c) = D at *
  obtain ⟨hp, hrp, hfac⟩ := exterior_arcsine_quartic_parameters ha hD hDsq hb
  generalize hp' : -(b + D) * (a⁻¹ * 2⁻¹) = p at *
  generalize hr' : -(b - D) * (a⁻¹ * 2⁻¹) = r at *
  have hC := neg_pos.2 ha
  have near : ∀ᶠ v in 𝓝 t, 1 < p * v ^ 2 ∧ 0 < 1 - r * v ^ 2 := hF.2.mono fun v hv =>
    exterior_arcsine_quartic_factors hrp (pos_of_mul_pos_right
      ((hfac v) ▸ pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)) hC.le)
  have bounds := near.mono fun v (h : 1 < p * v ^ 2 ∧ 0 < 1 - r * v ^ 2) =>
    let d := hasDerivAt_elliptic_exterior_arcsine hC hp hrp h.1 h.2
    And.intro d.1 d.2.1
  have hp'' : (-D + -b) * (a⁻¹ * 2⁻¹) = p := by rw [← hp']; ring
  have hr'' : (D - b) * (a⁻¹ * 2⁻¹) = r := by rw [← hr']; ring
  have hpi : 2 * a * (-D + -b)⁻¹ = p⁻¹ := by
    rw [← hp'', mul_inv, mul_inv, inv_inv, inv_inv]; ring
  have hbd : -D + -b ≠ 0 := fun h => hp.ne' (by rw [← hp'', h, zero_mul])
  have hg := sub_pos.2 hrp
  have h0 : ∀ᶠ v : ℝ in 𝓝 t, v ≠ 0 := near.mono fun _ hv h => by rw [h] at hv; norm_num at hv
  simp only [hp'', hr'', hpi]
  refine ⟨?_, ?_⟩
  · have rd : 4 * a * c ≤ b ^ 2 ∧ (¬a = 0 ∨ (PowerExtension.realWithHeads E).powDefined a (-1)) :=
      ⟨hΔ.le, Or.inl a0⟩
    refine ⟨⟨⟨⟨rd, hp.le⟩, ha.le⟩, Or.inl ⟨(Real.sqrt_pos.2 hp).ne', (Real.sqrt_pos.2 hC).ne'⟩⟩, ?_⟩
    refine ⟨⟨?_, ⟨rd, Or.inl ⟨hbd, a0⟩⟩⟩, ?_⟩
    · exact ⟨⟨⟨rd, near.mono fun _ h => h.1.le⟩, ⟨rd, hrp.le⟩,
        h0.mono fun _ h => Or.inl ⟨(Real.sqrt_pos.2 hg).ne', h⟩⟩,
        bounds.mono (fun _ h => by simpa only [div_eq_mul_inv, mul_inv, mul_comm (√(p - r))⁻¹] using h.1.1),
        bounds.mono (fun _ h => by simpa only [div_eq_mul_inv, mul_inv, mul_comm (√(p - r))⁻¹] using h.1.2)⟩
    · exact bounds.mono fun _ h => by simpa only [div_eq_mul_inv, mul_inv, mul_comm (√(p - r))⁻¹] using h.2
  · have ht := near.self_of_nhds
    rw [hfac]
    simpa only [div_eq_mul_inv, mul_inv, mul_comm (√p)⁻¹, mul_comm (√(p - r))⁻¹] using
      (hasDerivAt_elliptic_exterior_arcsine hC hp hrp ht.1 ht.2).2.2.1

/-- For positive `a`, use the folded arctangent on all three positive components. -/
def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm : CalculusRule :=
  { rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.id ++ "PositiveRealForm"
    result := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm.result
    conditions := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)] }

def rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads : List HeadSemantics := rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm.heads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  refine rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm_holds_real.2 E hE env ?_ t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm,
    rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs ⊢
  obtain ⟨hΔ, a0, b0, c0, ⟨-, hb⟩, ha⟩ := hcs
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have hD : 0 < b ^ 2 - 4 * a * c := sub_pos.mpr hΔ
  rw [← sub_eq_add_neg] at hb
  have hB := (mul_neg_of_neg_of_pos hb ha)
  rw [inv_mul_cancel_right₀ a0] at hB
  have hneg : b < 0 := by linarith [Real.sqrt_nonneg (b ^ 2 - 4 * a * c)]
  have hcmp : √(b ^ 2 - 4 * a * c) < -b := by linarith
  have hc : 0 < c := by
    have hsq := pow_lt_pow_left₀ hcmp (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hD.le] at hsq
    have hac : 0 < a * c := by nlinarith
    exact pos_of_mul_pos_right hac ha.le
  exact ⟨hΔ, ⟨Or.inl a0, mul_pos hc (inv_pos.2 ha)⟩, ⟨Or.inl a0, mul_neg_of_neg_of_pos hneg (inv_pos.2 ha)⟩,
    a0, b0, c0, ha⟩

private theorem exterior_arcsine_sample_sqrt : √(9 : ℝ) = 3 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

private def exteriorArcsinePositiveSample (s : String) : ℝ := if s = "b" then -5 else if s = "c" then 4 else 1

private theorem exterior_arcsine_positive_sample_near : ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), 0 < 1 + -(5 * v ^ 2) + 4 * v ^ 4 := by
  have hc : Continuous (fun v : ℝ => 1 + -(5 * v ^ 2) + 4 * v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm env 0 := by
  refine ⟨exteriorArcsinePositiveSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsinePositiveSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, exterior_arcsine_sample_sqrt]
  · filter_upwards [exterior_arcsine_positive_sample_near] with v hv
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormPositiveRealForm, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsinePositiveSample, Defined, eval, FieldInterpretation.real,
      intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hv.le, (Real.sqrt_pos.2 hv).ne']

private def exteriorArcsineNegativeSample (s : String) : ℝ := if s = "a" then -2 else 1

private theorem exterior_arcsine_negative_sample_near : ∀ᶠ v : ℝ in 𝓝 (2 : ℝ), 0 < -2 + v ^ 2 + v ^ 4 := by
  have hc : Continuous (fun v : ℝ => -2 + v ^ 2 + v ^ 4) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm env 2 := by
  refine ⟨exteriorArcsineNegativeSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineNegativeSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, exterior_arcsine_sample_sqrt]
  · filter_upwards [exterior_arcsine_negative_sample_near] with v hv
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedFormNegativeRealForm, rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineNegativeSample, Defined, eval, FieldInterpretation.real,
      intValue?_two_real, intValue?_neg_one_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hv.le, (Real.sqrt_pos.2 hv).ne']

/-- With `a = -2`, `b = c = 1`, `x = 2`, the quartic is 18 but the first printed root has radicand `-3`. -/
theorem rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) exteriorArcsineNegativeSample c := by
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineNegativeSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one,
      intValue?_two_real, intValue?_neg_one_real, exterior_arcsine_sample_sqrt]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorArcsineNegativeSample "x" v) rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [exterior_arcsine_negative_sample_near] with v hv
    norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineNegativeSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_two, intValue?_two_real,
      intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true, hv.le, (Real.sqrt_pos.2 hv).ne']
  have bad := (h.2 E hE exteriorArcsineNegativeSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule039OneOverSqrtQuarticTrinomialClosedForm, exteriorArcsineNegativeSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true,
    exterior_arcsine_sample_sqrt] at bad

end OSR.Rubi
