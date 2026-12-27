module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticExteriorQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real forms for the inverse square root on the exterior of a quartic trinomial. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def exteriorTrinomialResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let D := Expr.app2 .root (.app2 .add (.pow b (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) a) c)) (.int 2)
  let inv2c := Expr.pow (.app2 .mul (.int 2) c) (.int (-1))
  let r := Expr.app2 .root (.app2 .mul (.app2 .sub D b) inv2c) (.int 2)
  let s := Expr.app2 .root (.app2 .mul (.app2 .add D b) inv2c) (.int 2)
  .app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul r (.app2 .root c (.int 2))) (.int (-1))))
    (.head ⟨"rubi1", "EllipticF"⟩ (.args [.app1 .arcsin (.app2 .mul r (.pow x (.int (-1)))),
      .app2 .mul (.int (-1)) (.pow (.app2 .mul s (.pow r (.int (-1)))) (.int 2))]))

/-- The reciprocal coordinate gives a real primitive on both exterior components. -/
def rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm : CalculusRule :=
  { rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.id ++ "RealForm"
    result := exteriorTrinomialResult }

def rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.heads

/-- The reciprocal coordinate gives a real primitive on both exterior components. -/
def rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm : CalculusRule :=
  { rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.id ++ "RealForm"
    result := exteriorTrinomialResult }

def rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem exterior_trinomial_real_form {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.ellipticF]) (env : String → ℝ) (t : ℝ)
    (ha : env "a" < 0) (hc : 0 < env "c")
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) exteriorTrinomialResult) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) exteriorTrinomialResult)
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" t)
        rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.body) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticFHeadHasItsMeaning.real hE
  have hv (x m : ℝ) : E.head ⟨"rubi1", "EllipticF"⟩ [x, m] = Heads.realEllipticF x m := hf.val x m
  have hd (x m : ℝ) : E.headDefined ⟨"rubi1", "EllipticF"⟩ [x, m] ↔ Heads.RealEllipticDomain x m := hf.dom x m
  simp [exteriorTrinomialResult, rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have hD2 : 0 < b ^ 2 + -(4 * a * c) := by nlinarith [mul_neg_of_neg_of_pos ha hc, sq_nonneg b]
  have hD : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 hD2
  have hDsq : (√(b ^ 2 + -(4 * a * c))) ^ 2 = b ^ 2 - 4 * a * c := by rw [Real.sq_sqrt hD2.le]; ring
  generalize √(b ^ 2 + -(4 * a * c)) = D at *
  have hr₀ : 0 ≤ (D - b) / (2 * c) := by
    have hh : b ^ 2 < D ^ 2 := by nlinarith [mul_neg_of_neg_of_pos ha hc]
    exact div_nonneg (by nlinarith) (by positivity)
  have hs₀ : 0 ≤ (D + b) / (2 * c) := by
    have hh : b ^ 2 < D ^ 2 := by nlinarith [mul_neg_of_neg_of_pos ha hc]
    exact div_nonneg (by nlinarith) (by positivity)
  obtain ⟨hr, hs, he⟩ := exterior_quartic_parameters ha hc hD hDsq
  simp only [show c⁻¹ / 2 = (2 * c)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm], ← div_eq_mul_inv]
  generalize √((D - b) / (2 * c)) = r at *
  generalize √((D + b) / (2 * c)) = s at *
  have near : ∀ᶠ x in 𝓝 t, r ^ 2 < x ^ 2 := by
    filter_upwards [hF.2] with x hx
    have hp := pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hx id)
    rw [he] at hp
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hp hc.le) (by positivity))
  have bounds : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ -1 ≤ r / x ∧ r / x ≤ 1 ∧
      Heads.RealEllipticDomain (Real.arcsin (r / x)) (-(s / r) ^ 2) := near.mono fun x hx => by
    have h0 : x ≠ 0 := by rintro rfl; nlinarith
    have h1 : 0 < 1 - (r / x) ^ 2 := by
      rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero h0), one_mul]
      exact hx
    obtain ⟨hl, hu⟩ := neg_one_le_and_le_one_of_sq_eq rfl h1.le
    exact ⟨h0, hl, hu, (hasDerivAt_exterior_quartic_ellipticF (s := s) hr hc hx).1⟩
  have hdisc : 4 * a * c ≤ b ^ 2 := by linarith
  have hcd : c ≠ 0 := hc.ne'
  have rd : (4 * a * c ≤ b ^ 2 ∧ (c ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (2 * c) (-1))) ∧
      0 ≤ (D - b) / (2 * c) := ⟨⟨hdisc, Or.inl hcd⟩, hr₀⟩
  have sd : (4 * a * c ≤ b ^ 2 ∧ (c ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (2 * c) (-1))) ∧
      0 ≤ (D + b) / (2 * c) := ⟨⟨hdisc, Or.inl hcd⟩, hs₀⟩
  constructor
  · exact ⟨⟨⟨rd, hc.le⟩, Or.inl ⟨hr.ne', (Real.sqrt_pos.2 hc).ne'⟩⟩,
      ⟨⟨⟨rd, bounds.mono fun _ h => Or.inl h.1⟩,
        bounds.mono (fun _ h => h.2.1), bounds.mono (fun _ h => h.2.2.1)⟩,
        sd, rd, Or.inl hr.ne'⟩, bounds.mono (fun _ h => h.2.2.2)⟩
  · rw [he]
    simpa only [neg_mul, div_eq_mul_inv, mul_inv, mul_comm r⁻¹ (√c)⁻¹] using
      (hasDerivAt_exterior_quartic_ellipticF (s := s) hr hc near.self_of_nhds).2

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm.heads
      rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have hc1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] at hc1 hc2
  exact exterior_trinomial_real_form hE env t hc1 hc2 hF

theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm.heads
      rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have hc1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation] at hc1 hc2
  exact exterior_trinomial_real_form hE env t hc1 hc2 hF

private def exteriorTrinomialSample (s : String) : ℝ := if s = "a" then -2 else 1

private theorem exterior_trinomial_sample_near :
    ∀ᶠ x in 𝓝 (2 : ℝ), 0 < -2 + x ^ 2 + x ^ 4 := by
  have h : ContinuousAt (fun x : ℝ => -2 + x ^ 2 + x ^ 4) 2 := by fun_prop
  exact h (Ioi_mem_nhds (by norm_num))

private theorem exterior_sample_discriminant : √(9 : ℝ) = 3 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorTrinomialSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, exterior_sample_discriminant]
    exact ⟨3, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  · filter_upwards [exterior_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample,
      Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorTrinomialSample, ?_, ?_⟩
  · norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, exterior_sample_discriminant]
  · filter_upwards [exterior_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample,
      Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

/-- At `a = -2`, `b = c = 1`, `x = 2`, the integrand is defined but the printed result is not. -/
theorem rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) exteriorTrinomialSample c := by
    norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_two_real, intValue?_eq_some_iff, exterior_sample_discriminant]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorTrinomialSample "x" v) rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [exterior_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE exteriorTrinomialSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule035OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true, K.pow_neg_one,
    K.pow_two, intValue?_neg_one_real, intValue?_two_real, exterior_sample_discriminant] at bad
  have hb : (2 : ℝ) ≤ √2 := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mp bad.1.2 |>.trans_eq (one_mul _)
  have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hb 2
  rw [Real.sq_sqrt (by norm_num)] at hh
  norm_num at hh

/-- At `a = -2`, `b = c = 1`, `x = 2`, the integrand is defined but the printed result is not. -/
theorem rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) exteriorTrinomialSample c := by
    norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_two_real, intValue?_eq_some_iff, exterior_sample_discriminant]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update exteriorTrinomialSample "x" v) rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [exterior_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE exteriorTrinomialSample hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_01Rule036OneOverSqrtQuarticTrinomialClosedForm, exteriorTrinomialSample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true, K.pow_neg_one,
    K.pow_two, intValue?_neg_one_real, intValue?_two_real, exterior_sample_discriminant] at bad

end OSR.Rubi
