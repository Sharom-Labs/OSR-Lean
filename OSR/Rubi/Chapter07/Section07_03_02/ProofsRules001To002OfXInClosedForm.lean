module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules001To002
public import OSR.Toolkit.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ArctanhLogarithm
import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The two rules, for the argument `u = c x` or `1 / (c x)` with `x u' = k u`. -/
theorem Section07_03_02.hasDerivAt_ln_add_polyLog_two_arctanh {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : PolyLogDerivativeLaws I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    {u : 𝕜 → 𝕜} {a b k t : 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : t ≠ 0) (hu0 : u t ≠ 0)
    (hu : HasDerivAt u (k * (u t / t)) t) (hd : I.fnDefined .arctanh (u t))
    (hl : HasDerivAt (fun v => a * I.ln v) (a * t⁻¹) t) :
    HasDerivAt (fun v => a * I.ln v + (-b * 2⁻¹ * L 2 (-u v) + b * 2⁻¹ * L 2 (u v)))
      ((a + k * (b * I.fn .arctanh (u t))) * t⁻¹) t := by
  obtain ⟨m1, m2, m3⟩ := hat _ hd
  have e1 := pl.hasDerivAt_const_mul_comp (s := 1) (c := 1) (g := u) (by simpa using m1) hu0 hu
  have e2 := pl.hasDerivAt_const_mul_comp (s := 1) (c := -1) (g := u) (by simpa using m2) hu0 hu
  simp only [one_mul, neg_one_mul, one_add_one_eq_two] at e1 e2
  rw [pl.one _ m1] at e1
  rw [pl.one _ m2, sub_neg_eq_add] at e2
  refine (hl.fun_add ((e2.const_mul (-b * 2⁻¹)).fun_add
    (e1.const_mul (b * 2⁻¹)))).congr_deriv ?_
  rw [m3]
  field_simp
  ring

theorem Section07_03_02.arctanh_eq_half_ln_sub_ln_real (E : HeadInterpretation ℝ) (u : ℝ) (h : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh u) :
    u ∈ {x : ℝ | x < 1} ∧ -u ∈ {x : ℝ | x < 1} ∧ (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh u =
      ((FieldInterpretation.real.withHeadInterpretation E).ln (1 + u) - (FieldInterpretation.real.withHeadInterpretation E).ln (1 - u)) / 2 :=
  have h1 : -1 < u ∧ u < 1 := h
  ⟨h1.2, show -u < 1 by linarith, arctanh_eq_half_real_log_sub_log E u h⟩

theorem Section07_03_02.arctanh_eq_half_ln_sub_ln_complex (E : HeadInterpretation ℂ) (u : ℂ)
    (h : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh u) :
    u ∈ Heads.polyLogPlane ∧ -u ∈ Heads.polyLogPlane ∧ (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh u =
      ((FieldInterpretation.complex.withHeadInterpretation E).ln (1 + u) - (FieldInterpretation.complex.withHeadInterpretation E).ln (1 - u)) / 2 := by
  have h1 : 1 + u ∈ Complex.slitPlane ∧ 1 - u ∈ Complex.slitPlane := h
  refine ⟨?_, ?_, rfl⟩
  · simpa using one_sub_mem_polyLogPlane (E := E) _ h1.2
  · simpa using one_sub_mem_polyLogPlane (E := E) _ h1.1

/-- The rule at a point near which `ln x` has a value and `a ln x` has the right derivative. -/
theorem rubi07_03_02Rule001LinearInArctanhOverXClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (K : PowerDerivativeLaws I P)
    (pl : PolyLogDerivativeLaws I L D) (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_02Rule001LinearInArctanhOverXClosedForm.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined v)
    (hd : HasDerivAt (fun v => env "a" * I.ln v) (env "a" * t⁻¹) t) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_02Rule001LinearInArctanhOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_03_02Rule001LinearInArctanhOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_03_02Rule001LinearInArctanhOverXClosedForm.body) t := by
  simp [rubi07_03_02Rule001LinearInArctanhOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨ha, hx1⟩ := hF
  have hx0 : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx1.self_of_nhds
  have hm := ha.mono fun v hv => hat _ hv
  have hu : HasDerivAt (fun v => c * v) (1 * (c * t / t)) t := by
    refine ((hasDerivAt_id' t).const_mul c).congr_deriv ?_
    field_simp
  have H := Section07_03_02.hasDerivAt_ln_add_polyLog_two_arctanh pl hat (a := a) (b := b) (by norm_num) hx0 (by simp [hc, hx0]) hu
    ha.self_of_nhds hd
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · exact ⟨⟨hl, m2⟩, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul]
    ring

theorem rubi07_03_02Rule001LinearInArctanhOverXClosedForm_holds_of_laws [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_02Rule001LinearInArctanhOverXClosedForm.conditions (undefinedOnBranchCutsOf rubi07_03_02Rule001LinearInArctanhOverXClosedForm.body [.var "x"])
      rubi07_03_02Rule001LinearInArctanhOverXClosedForm.result := by
  refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalWithPowers] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  exact rubi07_03_02Rule001LinearInArctanhOverXClosedForm_result_hasDerivAt_integrand K pl hat (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule001LinearInArctanhOverXClosedForm])) (hF.mono fun v hv => hv.1)
    (hx.mono fun v hv => (hln _ hv).1) ((hln _ hx.self_of_nhds).2.const_mul _)

/-- Over ℝ the rule keeps an interval: with a point `t` it keeps `|t|`. -/
theorem rubi07_03_02Rule001LinearInArctanhOverXClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
    rubi07_03_02Rule001LinearInArctanhOverXClosedForm.conditions rubi07_03_02Rule001LinearInArctanhOverXClosedForm.body [.var "x"] := by
  rintro env hcs ⟨t, ht⟩
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule001LinearInArctanhOverXClosedForm])
  have h0 : t ≠ 0 := by
    have := (ne_zero_of_definedWithPowers_inv_real (.var "x") (ht.mono fun v hv => hv.2)).self_of_nhds
    simpa [evalWithPowers] using this
  have hs : {v : ℝ | DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" v) rubi07_03_02Rule001LinearInArctanhOverXClosedForm.body} ∈ 𝓝 |t| := by
    rcases abs_choice t with h | h
    · rwa [h]
    · rw [h]
      have := (continuous_neg.tendsto (-t)).eventually (by simpa using ht)
      filter_upwards [this, isOpen_ne.mem_nhds (neg_ne_zero.2 h0)] with v hv hv0
      have K := PowerDerivativeLaws.realWithHeads E
      have hv1 : (PowerExtension.realWithHeads E).powDefined v (-1) := Or.inr ⟨hv0, -1, by norm_num⟩
      have hv2 : (PowerExtension.realWithHeads E).powDefined (env "c" * v) (-1) :=
        Or.inr ⟨mul_ne_zero hc hv0, -1, by norm_num⟩
      simp [rubi07_03_02Rule001LinearInArctanhOverXClosedForm, DefinedWithPowers, evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hv1, hv2] at hv ⊢
      constructor <;> linarith [hv.1.1, hv.1.2]
  refine ⟨|t|, ?_⟩
  filter_upwards [hs, lt_mem_nhds (abs_pos.2 h0)] with v hv hv0
  exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv, by simpa [DefinedWithPowers, evalWithPowers] using hv0⟩

theorem rubi07_03_02Rule001LinearInArctanhOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule001LinearInArctanhOverXClosedForm.heads rubi07_03_02Rule001LinearInArctanhOverXClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => ⟨rubi07_03_02Rule001LinearInArctanhOverXClosedForm_branch_cuts_cover_real E, rubi07_03_02Rule001LinearInArctanhOverXClosedForm_holds_of_laws pow_half_defined_iff_pos_real
    (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE) (Section07_03_02.arctanh_eq_half_ln_sub_ln_real E)
    fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rubi07_03_02Rule001LinearInArctanhOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule001LinearInArctanhOverXClosedForm.heads rubi07_03_02Rule001LinearInArctanhOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => ⟨branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (HasNonzeroDerivativeNear.var t).congr fun v => by simp [evalWithPowers],
    rubi07_03_02Rule001LinearInArctanhOverXClosedForm_holds_of_laws complex_power_half_defined_iff_mem_slitPlane (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
      (Section07_03_02.arctanh_eq_half_ln_sub_ln_complex E)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

theorem rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase.heads rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  have ha : env "a" = 0 := by
    have := hcs (.eq (.var "a") (.int 0)) (by simp [rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase])
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
  have h0 := ne_zero_of_definedWithPowers_inv (E := E) (env := env) (x := "x") (t := t) (.var "x") (hF.mono fun v hv => hv.2)
  exact rubi07_03_02Rule001LinearInArctanhOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE) (Section07_03_02.arctanh_eq_half_ln_sub_ln_complex E)
    (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule001LinearInArctanhOverXClosedFormZeroConstantCase, rubi07_03_02Rule001LinearInArctanhOverXClosedForm])) hF
    (h0.mono fun v hv => by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hv)
    (by simpa [ha] using hasDerivAt_const t (0 : ℂ))

/-- The rule at a point near which `ln x` has a value and `a ln x` has the right derivative. -/
theorem rubi07_03_02Rule002LinearInArccothOverXClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (K : PowerDerivativeLaws I P)
    (pl : PolyLogDerivativeLaws I L D) (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_02Rule002LinearInArccothOverXClosedForm.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined v)
    (hd : HasDerivAt (fun v => env "a" * I.ln v) (env "a" * t⁻¹) t) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_02Rule002LinearInArccothOverXClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_03_02Rule002LinearInArccothOverXClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_03_02Rule002LinearInArccothOverXClosedForm.body) t := by
  simp [rubi07_03_02Rule002LinearInArccothOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨hv1, ha⟩, hx1⟩ := hF
  have hx0 : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx1.self_of_nhds
  have ha : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh ((c * v)⁻¹) := by simpa only [mul_inv_rev] using ha
  have hm := ha.mono fun v hv => hat _ hv
  have hu : HasDerivAt (fun v => (c * v)⁻¹) ((-1) * ((c * t)⁻¹ / t)) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_inv (mul_ne_zero hc hx0)).congr_deriv ?_
    field_simp
  have H := Section07_03_02.hasDerivAt_ln_add_polyLog_two_arctanh pl hat (a := a) (b := -b) (by norm_num) hx0 (by simp [hc, hx0]) hu
    ha.self_of_nhds hd
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [mul_inv_rev] at m1 m2
    exact ⟨⟨hl, hv1, m2⟩, hv1, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul]
    ring

theorem rubi07_03_02Rule002LinearInArccothOverXClosedForm_holds_of_laws [CharZero 𝕜] {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I L D)
    (hat : ∀ u, I.fnDefined .arctanh u → u ∈ D ∧ -u ∈ D ∧
      I.fn .arctanh u = (I.ln (1 + u) - I.ln (1 - u)) / 2)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_02Rule002LinearInArccothOverXClosedForm.conditions (undefinedOnBranchCutsOf rubi07_03_02Rule002LinearInArccothOverXClosedForm.body [.var "x"])
      rubi07_03_02Rule002LinearInArccothOverXClosedForm.result := by
  refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalWithPowers] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  exact rubi07_03_02Rule002LinearInArccothOverXClosedForm_result_hasDerivAt_integrand K pl hat (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule002LinearInArccothOverXClosedForm])) (hF.mono fun v hv => hv.1)
    (hx.mono fun v hv => (hln _ hv).1) ((hln _ hx.self_of_nhds).2.const_mul _)

/-- Over ℝ the rule keeps an interval: with a point `t` it keeps `|t|`. -/
theorem rubi07_03_02Rule002LinearInArccothOverXClosedForm_branch_cuts_cover_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
    rubi07_03_02Rule002LinearInArccothOverXClosedForm.conditions rubi07_03_02Rule002LinearInArccothOverXClosedForm.body [.var "x"] := by
  rintro env hcs ⟨t, ht⟩
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule002LinearInArccothOverXClosedForm])
  have h0 : t ≠ 0 := by
    have := (ne_zero_of_definedWithPowers_inv_real (.var "x") (ht.mono fun v hv => hv.2)).self_of_nhds
    simpa [evalWithPowers] using this
  have hs : {v : ℝ | DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" v) rubi07_03_02Rule002LinearInArccothOverXClosedForm.body} ∈ 𝓝 |t| := by
    rcases abs_choice t with h | h
    · rwa [h]
    · rw [h]
      have := (continuous_neg.tendsto (-t)).eventually (by simpa using ht)
      filter_upwards [this, isOpen_ne.mem_nhds (neg_ne_zero.2 h0)] with v hv hv0
      have K := PowerDerivativeLaws.realWithHeads E
      have hv1 : (PowerExtension.realWithHeads E).powDefined v (-1) := Or.inr ⟨hv0, -1, by norm_num⟩
      have hv2 : (PowerExtension.realWithHeads E).powDefined (env "c" * v) (-1) :=
        Or.inr ⟨mul_ne_zero hc hv0, -1, by norm_num⟩
      simp [rubi07_03_02Rule002LinearInArccothOverXClosedForm, DefinedWithPowers, evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hv1, hv2] at hv ⊢
      constructor <;> linarith [hv.1.2.1, hv.1.2.2]
  refine ⟨|t|, ?_⟩
  filter_upwards [hs, lt_mem_nhds (abs_pos.2 h0)] with v hv hv0
  exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv, by simpa [DefinedWithPowers, evalWithPowers] using hv0⟩

theorem rubi07_03_02Rule002LinearInArccothOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule002LinearInArccothOverXClosedForm.heads rubi07_03_02Rule002LinearInArccothOverXClosedForm .real :=
  ⟨polyLog_allHeadsHaveMeaning_real, fun E hE => ⟨rubi07_03_02Rule002LinearInArccothOverXClosedForm_branch_cuts_cover_real E, rubi07_03_02Rule002LinearInArccothOverXClosedForm_holds_of_laws pow_half_defined_iff_pos_real
    (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real hE) (Section07_03_02.arctanh_eq_half_ln_sub_ln_real E)
    fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rubi07_03_02Rule002LinearInArccothOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule002LinearInArccothOverXClosedForm.heads rubi07_03_02Rule002LinearInArccothOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE => ⟨branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (HasNonzeroDerivativeNear.var t).congr fun v => by simp [evalWithPowers],
    rubi07_03_02Rule002LinearInArccothOverXClosedForm_holds_of_laws complex_power_half_defined_iff_mem_slitPlane (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE)
      (Section07_03_02.arctanh_eq_half_ln_sub_ln_complex E)
      fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

theorem rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase.heads rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨polyLog_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  have ha : env "a" = 0 := by
    have := hcs (.eq (.var "a") (.int 0)) (by simp [rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase])
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
  have h0 := ne_zero_of_definedWithPowers_inv (E := E) (env := env) (x := "x") (t := t) (.var "x") (hF.mono fun v hv => hv.2)
  exact rubi07_03_02Rule002LinearInArccothOverXClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E) (PolyLogDerivativeLaws.complex hE) (Section07_03_02.arctanh_eq_half_ln_sub_ln_complex E)
    (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_02Rule002LinearInArccothOverXClosedFormZeroConstantCase, rubi07_03_02Rule002LinearInArccothOverXClosedForm])) hF
    (h0.mono fun v hv => by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hv)
    (by simpa [ha] using hasDerivAt_const t (0 : ℂ))

end

end OSR.Rubi
