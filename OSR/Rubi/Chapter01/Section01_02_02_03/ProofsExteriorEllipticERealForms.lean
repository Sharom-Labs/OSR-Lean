module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticExteriorQuartic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! Real forms for a quadratic numerator over the square root of an exterior quartic. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The `EllipticE` primitive after factoring the quartic and replacing the amplitude by `r/x`. -/
def exteriorQuarticEResult (b : Expr) : Expr :=
  let a := Expr.var "a"
  let c := Expr.var "c"
  let x := Expr.var "x"
  let e := Expr.var "e"
  let x2 := Expr.pow x (.int 2)
  let x4 := Expr.pow x (.int 4)
  let D := Expr.app2 .root (.app2 .add (.pow b (.int 2)) (.app2 .mul (.app2 .mul (.int (-4)) a) c)) (.int 2)
  let inv2c := Expr.pow (.app2 .mul (.int 2) c) (.int (-1))
  let r := Expr.app2 .root (.app2 .mul (.app2 .sub D b) inv2c) (.int 2)
  let s := Expr.app2 .root (.app2 .mul (.app2 .add D b) inv2c) (.int 2)
  let A := Expr.app2 .add (.app2 .add a (.app2 .mul b x2)) (.app2 .mul c x4)
  .app2 .mul e (.app2 .add
    (.app2 .mul (.app2 .root A (.int 2)) (.pow (.app2 .mul c x) (.int (-1))))
    (.app2 .mul (.app2 .mul r (.pow (.app2 .root c (.int 2)) (.int (-1))))
      (.head ⟨"rubi1", "EllipticE"⟩ (.args [.app1 .arcsin (.app2 .mul r (.pow x (.int (-1)))),
        .app2 .mul (.int (-1)) (.pow (.app2 .mul s (.pow r (.int (-1)))) (.int 2))]))))

/-- A real primitive on both exterior components, with the original coefficient conditions. -/
def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm : CalculusRule :=
  { rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "RealForm"
    result := exteriorQuarticEResult (.var "b") }

def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

/-- A real primitive on both exterior components, with the original coefficient conditions. -/
def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm : CalculusRule :=
  { rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.id ++ "RealForm"
    result := exteriorQuarticEResult (.int 0) }

def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads

/-- A real primitive on both exterior components, with the original coefficient conditions. -/
def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm : CalculusRule :=
  { rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.id ++ "RealForm"
    result := exteriorQuarticEResult (.int 0) }

def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm.heads : List HeadSemantics :=
  rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads

private theorem exterior_elliptic_e_trinomial {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.ellipticE]) (env : String → ℝ) (t : ℝ)
    (ha : env "a" < 0) (hc : 0 < env "c")
    (hde : 2 * env "c" * env "d" - env "e" * (env "b" - √(env "b" ^ 2 + -(4 * env "a" * env "c"))) = 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (exteriorQuarticEResult (.var "b"))) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (exteriorQuarticEResult (.var "b")))
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" t)
        rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticEHeadHasItsMeaning.real hE
  have hv (x m : ℝ) : E.head ⟨"rubi1", "EllipticE"⟩ [x, m] = Heads.realEllipticE x m := hf.val x m
  have hd (x m : ℝ) : E.headDefined ⟨"rubi1", "EllipticE"⟩ [x, m] ↔ Heads.RealEllipticEDomain x m := hf.dom x m
  simp [-Real.sqrt_div, -Real.sqrt_mul, exteriorQuarticEResult, rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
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
  generalize er : √((D - b) / (2 * c)) = r at *
  generalize √((D + b) / (2 * c)) = s at *
  have near : ∀ᶠ x in 𝓝 t, r ^ 2 < x ^ 2 := by
    filter_upwards [hF.2] with x hx
    have hp := pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hx id)
    rw [he] at hp
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hp hc.le) (by positivity))
  have bounds : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ -1 ≤ r / x ∧ r / x ≤ 1 ∧
      Heads.RealEllipticEDomain (Real.arcsin (r / x)) (-(s / r) ^ 2) := near.mono fun x hx => by
    have h0 : x ≠ 0 := by rintro rfl; nlinarith
    have h1 : 0 < 1 - (r / x) ^ 2 := by
      rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero h0), one_mul]
      exact hx
    obtain ⟨hl, hu⟩ := neg_one_le_and_le_one_of_sq_eq rfl h1.le
    exact ⟨h0, hl, hu, (hasDerivAt_exterior_quartic_ellipticE (s := s) hr hc hx).1⟩
  have hdisc : 4 * a * c ≤ b ^ 2 := by linarith
  have hcd : c ≠ 0 := hc.ne'
  have rd : (4 * a * c ≤ b ^ 2 ∧ (c ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (2 * c) (-1))) ∧
      0 ≤ (D - b) / (2 * c) := ⟨⟨hdisc, Or.inl hcd⟩, hr₀⟩
  have sd : (4 * a * c ≤ b ^ 2 ∧ (c ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (2 * c) (-1))) ∧
      0 ≤ (D + b) / (2 * c) := ⟨⟨hdisc, Or.inl hcd⟩, hs₀⟩
  have hnum : d + e * t ^ 2 = e * (t ^ 2 - r ^ 2) := by
    have hnr : 2 * c * r ^ 2 = D - b := by
      rw [← er, Real.sq_sqrt hr₀]
      field_simp
    have h0 : 2 * c * (d + e * r ^ 2) = 0 := by linear_combination hde + e * hnr
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    linear_combination h1
  constructor
  · exact ⟨⟨hF.1, bounds.mono fun _ h => Or.inl ⟨hcd, h.1⟩⟩,
      ⟨rd, hc.le, Or.inl (Real.sqrt_pos.2 hc).ne'⟩,
      ⟨⟨⟨rd, bounds.mono fun _ h => Or.inl h.1⟩,
        bounds.mono (fun _ h => h.2.1), bounds.mono (fun _ h => h.2.2.1)⟩,
        sd, rd, Or.inl hr.ne'⟩, bounds.mono (fun _ h => h.2.2.2)⟩
  · rw [hnum]
    simp only [he]
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm c⁻¹] using
      (hasDerivAt_exterior_quartic_ellipticE (s := s) hr hc near.self_of_nhds).2.const_mul e

private theorem exterior_elliptic_e_binomial {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.ellipticE]) (env : String → ℝ) (t : ℝ)
    (ha : env "a" < 0) (hc : 0 < env "c")
    (hde : env "c" * env "d" + env "e" * √(-(env "a" * env "c")) = 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (exteriorQuarticEResult (.int 0))) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (exteriorQuarticEResult (.int 0)))
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" t)
        rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hf := EllipticEHeadHasItsMeaning.real hE
  have hv (x m : ℝ) : E.head ⟨"rubi1", "EllipticE"⟩ [x, m] = Heads.realEllipticE x m := hf.val x m
  have hd (x m : ℝ) : E.headDefined ⟨"rubi1", "EllipticE"⟩ [x, m] ↔ Heads.RealEllipticEDomain x m := hf.dom x m
  simp [-Real.sqrt_div, -Real.sqrt_mul, exteriorQuarticEResult, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hv, hd, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have e0 : √(-(4 * a * c)) = 2 * √(-(a * c)) := by
    rw [show -(4 * a * c) = 4 * -(a * c) by ring, Real.sqrt_mul (by norm_num),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (show (4 : ℝ) = 2 ^ 2 by norm_num)]
  have hde' : 2 * c * d + e * √(-(4 * a * c)) = 0 := by rw [e0]; linear_combination 2 * hde
  have hD2 : 0 < -(4 * a * c) := by nlinarith [mul_neg_of_neg_of_pos ha hc]
  have hD : 0 < √(-(4 * a * c)) := Real.sqrt_pos.2 hD2
  have hDsq : (√(-(4 * a * c))) ^ 2 = (0 : ℝ) ^ 2 - 4 * a * c := by
    rw [Real.sq_sqrt hD2.le]; ring
  generalize √(-(4 * a * c)) = D at *
  have hr₀ : 0 ≤ D / (2 * c) := by positivity
  have hh := exterior_quartic_parameters (b := 0) ha hc hD hDsq
  simp only [sub_zero, zero_add, zero_mul, add_zero] at hh
  obtain ⟨hr, _, he⟩ := hh
  simp only [show c⁻¹ / 2 = (2 * c)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm], ← div_eq_mul_inv]
  generalize er : √(D / (2 * c)) = r at *
  have near : ∀ᶠ x in 𝓝 t, r ^ 2 < x ^ 2 := by
    filter_upwards [hF.2] with x hx
    have hp := pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hx id)
    rw [he] at hp
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hp hc.le) (by positivity))
  have bounds : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ -1 ≤ r / x ∧ r / x ≤ 1 ∧
      Heads.RealEllipticEDomain (Real.arcsin (r / x)) (-(r / r) ^ 2) := near.mono fun x hx => by
    have h0 : x ≠ 0 := by rintro rfl; nlinarith
    have h1 : 0 < 1 - (r / x) ^ 2 := by
      rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero h0), one_mul]
      exact hx
    obtain ⟨hl, hu⟩ := neg_one_le_and_le_one_of_sq_eq rfl h1.le
    exact ⟨h0, hl, hu, (hasDerivAt_exterior_quartic_ellipticE (s := r) hr hc hx).1⟩
  have hdisc : 4 * a * c ≤ 0 := by linarith
  have hcd : c ≠ 0 := hc.ne'
  have rd : (4 * a * c ≤ 0 ∧ (c ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined (2 * c) (-1))) ∧
      0 ≤ D / (2 * c) := ⟨⟨hdisc, Or.inl hcd⟩, hr₀⟩
  have hnum : d + e * t ^ 2 = e * (t ^ 2 - r ^ 2) := by
    have hnr : 2 * c * r ^ 2 = D := by
      rw [← er, Real.sq_sqrt hr₀]
      field_simp
    have h0 : 2 * c * (d + e * r ^ 2) = 0 := by linear_combination hde' + e * hnr
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    linear_combination h1
  constructor
  · exact ⟨⟨hF.1, bounds.mono fun _ h => Or.inl ⟨hcd, h.1⟩⟩,

      ⟨rd, hc.le, Or.inl (Real.sqrt_pos.2 hc).ne'⟩,
      ⟨⟨⟨rd, bounds.mono fun _ h => Or.inl h.1⟩,
        bounds.mono (fun _ h => h.2.1), bounds.mono (fun _ h => h.2.2.1)⟩,
        rd, Or.inl hr.ne'⟩, bounds.mono (fun _ h => h.2.2.2)⟩
  · rw [hnum]
    simp only [he]
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm c⁻¹] using
      (hasDerivAt_exterior_quartic_ellipticE (s := r) hr hc near.self_of_nhds).2.const_mul e

theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm.heads
      rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hc1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hd := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, intValue?_two_real] at hc1 hc2 hd
  apply exterior_elliptic_e_trinomial hE env t hc1 hc2 _ hF
  linarith [hd.2]

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm.heads
      rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hc1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hd := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, intValue?_two_real] at hc1 hc2 hd
  apply exterior_elliptic_e_binomial hE env t hc1 hc2 _ hF
  linarith [hd.2]

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm.heads
      rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hc1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have hc2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hd := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, K.pow_two, intValue?_two_real] at hc1 hc2 hd
  apply exterior_elliptic_e_binomial hE env t hc1 hc2 _ hF
  linarith [hd.2]

private def exteriorESample (a d : ℝ) (s : String) : ℝ := if s = "a" then a else if s = "d" then d else 1

private theorem exterior_e_trinomial_sample_near : ∀ᶠ x in 𝓝 (2 : ℝ), 0 < -2 + x ^ 2 + x ^ 4 := by
  have h : ContinuousAt (fun x : ℝ => -2 + x ^ 2 + x ^ 4) 2 := by fun_prop
  exact h (Ioi_mem_nhds (by norm_num))

private theorem exterior_e_binomial_sample_near : ∀ᶠ x in 𝓝 (2 : ℝ), 0 < -1 + x ^ 4 := by
  have h : ContinuousAt (fun x : ℝ => -1 + x ^ 4) 2 := by fun_prop
  exact h (Ioi_mem_nhds (by norm_num))

private theorem exterior_e_sample_discriminant : √(9 : ℝ) = 3 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorESample (-2) (-1), ?_, ?_⟩
  · norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorESample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, exterior_e_sample_discriminant]
  · filter_upwards [exterior_e_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm, rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorESample, Defined, eval, FieldInterpretation.real,
      intValue?_neg_one_real, intValue?_two_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

/-- The printed result is not real-defined at `a = -2`, `b = c = e = 1`, `d = -1`, `x = 2`. -/
theorem rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (exteriorESample (-2) (-1)) c := by
    norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorESample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_two_real, intValue?_eq_some_iff, exterior_e_sample_discriminant]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update (exteriorESample (-2) (-1)) "x" v) rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [exterior_e_trinomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorESample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE (exteriorESample (-2) (-1)) hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, exteriorESample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true, K.pow_neg_one,
    K.pow_two, intValue?_neg_one_real, intValue?_two_real, exterior_e_sample_discriminant] at bad

theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorESample (-1) (-1), ?_, ?_⟩
  · norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, exterior_e_sample_discriminant]
    exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

  · filter_upwards [exterior_e_binomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, Defined, eval, FieldInterpretation.real,
      intValue?_neg_one_real, intValue?_two_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

/-- The printed result is not real-defined at `a = -1`, `b = c = e = 1`, `d = -1`, `x = 2`. -/
theorem rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (exteriorESample (-1) (-1)) c := by
    norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_two_real, intValue?_eq_some_iff, exterior_e_sample_discriminant]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update (exteriorESample (-1) (-1)) "x" v) rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_e_binomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE (exteriorESample (-1) (-1)) hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true, K.pow_neg_one,
    K.pow_two, intValue?_neg_one_real, intValue?_two_real, exterior_e_sample_discriminant] at bad
  have hb : 2 * √(2 : ℝ) ≤ √3 := by
    have h3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
    rw [← mul_div_assoc] at bad
    simpa using (div_le_iff₀ h3).mp bad.1.2
  have hh := pow_le_pow_left₀ (show 0 ≤ 2 * √(2 : ℝ) by positivity) hb 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hh
  norm_num at hh

theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_applies_real :
    ∃ env, RuleAppliesAt FieldInterpretation.real rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm env 2 := by
  refine ⟨exteriorESample (-1) (-1), ?_, ?_⟩
  · norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample,
      Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, exterior_e_sample_discriminant]
  · filter_upwards [exterior_e_binomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm, rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, Defined, eval, FieldInterpretation.real,
      intValue?_neg_one_real, intValue?_two_real,
      show intValue? (4 : ℝ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num),
      hx.le, (Real.sqrt_pos.2 hx).ne']

/-- The printed result is not real-defined at `a = -1`, `b = c = e = 1`, `d = -1`, `x = 2`. -/
theorem rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (exteriorESample (-1) (-1)) c := by
    norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, intValue?_two_real, intValue?_eq_some_iff, exterior_e_sample_discriminant]
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update (exteriorESample (-1) (-1)) "x" v) rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [exterior_e_binomial_sample_near] with x hx
    norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real,
      hx.le, (Real.sqrt_pos.2 hx).ne']
  have bad := (h.2 E hE (exteriorESample (-1) (-1)) hc 2 hF).1.self_of_nhds
  norm_num [rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm, exteriorESample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true, K.pow_neg_one,
    K.pow_two, intValue?_neg_one_real, intValue?_two_real, exterior_e_sample_discriminant] at bad

end OSR.Rubi
