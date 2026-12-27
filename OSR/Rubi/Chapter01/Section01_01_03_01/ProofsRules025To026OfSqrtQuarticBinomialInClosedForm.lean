module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticReciprocalQuartic

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: real forms for exterior quartics -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The common reciprocal-amplitude result for the two real forms. -/
def exteriorQuarticResult : Expr :=
  let q := Expr.app2 .root (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a"))
    (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 2)
  .app2 .mul (.app2 .mul (.int (-1))
    (.pow (.app2 .mul q (.app2 .root (.var "b") (.int 2))) (.int (-1))))
    (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin
      (.app2 .mul q (.pow (.var "x") (.int (-1)))), .int (-1)]))

/-- A real primitive on both components of `a + b x⁴ > 0`, using the reciprocal amplitude. -/
def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm : CalculusRule :=
  { rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm with
    id := rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.id ++ "RealForm"
    result := exteriorQuarticResult }

def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads

/-- A real primitive on both components of `a + b x⁴ > 0`, using the reciprocal amplitude. -/
def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm : CalculusRule :=
  { rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm with
    id := rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.id ++ "RealForm"
    result := exteriorQuarticResult }

def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads

private theorem exterior_quartic_real_form {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.ellipticF]) (env : String → ℝ) (t : ℝ)
    (ha : env "a" < 0) (hb : 0 < env "b")
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) exteriorQuarticResult) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) exteriorQuarticResult)
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" t)
        rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.body) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticFHeadHasItsMeaning.real hE
  simp [exteriorQuarticResult, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hf.val, hf.dom, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hF ⊢
  have hv (x m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [x, m] = Heads.realEllipticF x m := hf.val x m
  have hd (x m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [x, m] ↔ Heads.RealEllipticDomain x m := hf.dom x m
  simp only [hv, hd]
  generalize env "a" = a, env "b" = b at *
  have hp : 0 < -(a * b⁻¹) := neg_pos.mpr (mul_neg_of_neg_of_pos ha (inv_pos.mpr hb))
  let q : ℝ := √√(-(a * b⁻¹))
  have hq : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 hp)
  have hq4 : q^4 = -(a * b⁻¹) := by
    dsimp [q]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have he (x : ℝ) : b * (x^4 - q^4) = a + b * x^4 := by
    rw [hq4]
    field_simp
    ring
  have near : ∀ᶠ x in 𝓝 t, q^4 < x^4 := by
    filter_upwards [hF.2] with x hx
    have hpos := pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hx id)
    rw [← he] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos hb.le)
  have hb0 : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hdis : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ -1 ≤ q * x⁻¹ ∧ q * x⁻¹ ≤ 1 := near.mono fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
      exact (not_lt_of_ge (pow_nonneg hq.le 4)) hx
    have hy := reciprocal_quartic_arcsin_domain hx
    rw [div_eq_mul_inv] at hy
    exact ⟨hx0, neg_one_le_and_le_one_of_sq_eq rfl hy.le⟩
  constructor
  · refine ⟨⟨⟨⟨Or.inl hb.ne', by linarith⟩, hb.le⟩, Or.inl ⟨(Real.sqrt_pos.2 hp).ne', hb0⟩⟩, ?_⟩
    refine ⟨⟨⟨⟨Or.inl hb.ne', by linarith⟩, hdis.mono fun _ hx => Or.inl hx.1⟩,
      hdis.mono (fun _ hx => hx.2.1), hdis.mono (fun _ hx => hx.2.2)⟩,
      Eventually.of_forall (fun _ => Heads.realEllipticDomain_of_lt_one (by norm_num) _)⟩
  · rw [← he]
    simpa only [div_eq_mul_inv, mul_inv, neg_mul, mul_comm (√b)⁻¹] using
      hasDerivAt_reciprocal_quartic_ellipticF hq hb near.self_of_nhds

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm.heads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm.heads, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads, Heads.ellipticF],
    fun E hE env hc t hF => ?_⟩
  have hc1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] at hc1 hc2
  exact exterior_quartic_real_form hE env t hc1 hc2 hF

theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm.heads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm.heads, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads, Heads.ellipticF],
    fun E hE env hc t hF => ?_⟩
  have hc1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] at hc1 hc2
  exact exterior_quartic_real_form hE env t hc1 hc2 hF

private def exteriorQuarticSample (s : String) : ℝ := if s = "a" then -1 else 1

private theorem exterior_quartic_sample_near :
    ∀ᶠ x in 𝓝 (2 : ℝ), 0 < -1 + x ^ 4 := by
  have h : ContinuousAt (fun x : ℝ => -1 + x ^ 4) 2 := by fun_prop
  exact h (Ioi_mem_nhds (by norm_num))

theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorQuarticSample, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_eq_some_iff, intValue?_neg_one_real]
    exact ⟨1, by norm_num⟩
  · filter_upwards [exterior_quartic_sample_near] with x hx
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedFormRealForm, rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, Defined, eval, FieldInterpretation.real,
      intValue?_neg_one_real, intValue?_two_real, show intValue? (4 : ℝ) = some 4 from
        (intValue?_eq_some_iff _ _).mpr (by norm_num), hx.le, (Real.sqrt_pos.2 hx).ne']

/-- At `a = -1`, `b = 1`, `x = 2`, the integrand is defined, but the printed arcsine argument
has square `8/3`. -/
theorem rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) exteriorQuarticSample c := by
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorQuarticSample "x" v) rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_quartic_sample_near] with x hx
    norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true,
      intValue?_neg_one_real, intValue?_two_real, hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE exteriorQuarticSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_four_real, pow_four_defined_iff_true, K.pow_neg_one, K.pow_two, intValue?_neg_one_real, intValue?_two_real] at bad
  have hb : 2 * √(2 : ℝ) ≤ √3 := by
    have h3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
    rw [← mul_div_assoc] at bad
    simpa using (div_le_iff₀ h3).mp bad.1.2
  have hh := pow_le_pow_left₀ (show 0 ≤ 2 * √(2 : ℝ) by positivity) hb 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hh
  norm_num at hh

theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorQuarticSample, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, Condition.Holds, Defined, eval,
      FieldInterpretation.real, intValue?_eq_some_iff, intValue?_neg_one_real]
  · filter_upwards [exterior_quartic_sample_near] with x hx
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedFormRealForm, rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, Defined, eval, FieldInterpretation.real,
      intValue?_neg_one_real, intValue?_two_real, show intValue? (4 : ℝ) = some 4 from
        (intValue?_eq_some_iff _ _).mpr (by norm_num), hx.le, (Real.sqrt_pos.2 hx).ne']

/-- At `a = -1`, `b = 1`, `x = 2`, the integrand is defined, but the printed arcsine argument
has square `8/3`. -/
theorem rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) exteriorQuarticSample c := by
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorQuarticSample "x" v) rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_quartic_sample_near] with x hx
    norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true,
      intValue?_neg_one_real, intValue?_two_real, hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE exteriorQuarticSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm, exteriorQuarticSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_four_real, pow_four_defined_iff_true, K.pow_neg_one, K.pow_two, intValue?_neg_one_real, intValue?_two_real] at bad

end OSR.Rubi
