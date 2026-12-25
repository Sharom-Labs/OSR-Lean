module

public import OSR.FractionalPower.HalfPowers
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Branch cuts of arctangents without a condition on the coefficient

`branchCutsAreThin_of_moves` asks for `c ≠ 0`.  For `arctan(c x)` and its relatives the case `c = 0` is no
exception: then `1 + (c x)² = 1` is off the cut, and `arctan((c x)⁻¹)` has no value.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F : Expr}

/-- The cuts are thin if they are for `c ≠ 0`, and if nothing lies on them for `c = 0`. -/
theorem branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane {es : List Expr} (c : String)
    (h : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x
      (.ne (.var c) (.int 0) :: cs) F es)
    (h0 : ∀ env : String → ℂ, env c = 0 →
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → ∀ v : ℂ,
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) F →
        ∀ e ∈ es, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env x v) e ∧
          evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) e ∈
            Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F es := by
  intro env hcs t hF
  by_cases hc : env c = 0
  · exact (hF.eventually_nhds.mono fun s hs => hs.mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_complex F es).2 ⟨hv, h0 env hc hcs v hv⟩).frequently
  · exact h env (List.forall_mem_cons.2
      ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc, hcs⟩) t hF

/-- Conditions that follow from the others may be used. -/
theorem branchCutsAreThin_of_implied {cs' : List Condition} {es : List Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
        ∀ c ∈ cs', ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (h' : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs' F es) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F es :=
  fun env hcs => h' env (h env hcs)

/-- `1 + z²` is defined where `z` is. -/
theorem definedWithPowers_one_add_sq {env : String → ℂ} {z : Expr}
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env z) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env
      (.app2 .add (.int 1) (.pow z (.int 2))) :=
  ⟨trivial, h, trivial, .inl ⟨rfl, 2, (intValue?_eq_some_iff _ _).2 (by simp [evalWithPowers]), by simp⟩⟩

/-- The branch cuts of `arctan(c x)`. -/
theorem branchCutsAreThin_arctan {c : String} (hc : c ≠ x)
    (hw : containsSubterm (.app2 .mul (.var c) (.var x)) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .add (.int 1) (.pow (.app2 .mul (.var c) (.var x)) (.int 2))] := by
  refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane c (branchCutsAreThin_of_moves ?_) fun env h0 _ v hv e he => ?_
  · simp [cutIsThinByShape, variesWithVariableUnderConditions, freeOf, isNonzeroUnderConditions, Condition.saysNonzero, hasFactor, hc, hw]
  · obtain rfl := List.mem_singleton.1 he
    refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm F hw).1 hv), ?_⟩
    simp [evalWithPowers, Function.update_of_ne hc, h0, (PowerDerivativeLaws.complexWithHeads E).pow_two]

/-- The branch cuts of `arctan((c x)⁻¹)`. -/
theorem branchCutsAreThin_arctan_inv {c : String} (hc : c ≠ x)
    (hw : containsSubterm (.pow (.app2 .mul (.var c) (.var x)) (.int (-1))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var c) (.var x)) (.int (-1))) (.int 2))] := by
  refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane c (branchCutsAreThin_of_moves ?_) fun env h0 _ v hv e he => ?_
  · simp [cutIsThinByShape, variesWithVariableUnderConditions, freeOf, isNonzeroUnderConditions, Condition.saysNonzero, hasFactor, hc, hw]
  · have h1 := ((definedWithPowers_of_containsSubterm F hw).1 hv).2.2
    simp only [evalWithPowers, Function.update_of_ne hc, h0, zero_mul] at h1
    exact absurd rfl ((PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using h1))

/-! ### `arctan(c x / √(a + b x²))` with `b = -c²`

Here `1 + z² = a / (a + b x²)`, and `1 + z⁻² = a / (c x)²`. -/

/-- `c x / √(a + b x²)`. -/
def cTimesXOverSqrtQuadraticBinomial (a b c x : String) : Expr :=
  .app2 .mul (.app2 .mul (.var c) (.var x)) (.pow (.app2 .root (.app2 .add (.var a)
    (.app2 .mul (.var b) (.pow (.var x) (.int 2)))) (.int 2)) (.int (-1)))

variable {a b c : String}

/-- What the domain of `c x / √(a + b x²)` says. -/
theorem cTimesXOverSqrtQuadraticBinomial_defined_and_value {env : String → ℂ} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) (v : ℂ)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
      (cTimesXOverSqrtQuadraticBinomial a b c x)) :
    ∃ r : ℂ, r ≠ 0 ∧ r ^ 2 = env a + env b * v ^ 2 ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
        (cTimesXOverSqrtQuadraticBinomial a b c x) = env c * v * r⁻¹ := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  obtain ⟨-, ⟨-, -, hr⟩, -, h1⟩ := h
  simp only [evalWithPowers, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_self,
    Expr.closed, Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_two] at hr h1
  refine ⟨_, K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using h1), ic.root_sq _ hr, ?_⟩
  simp [cTimesXOverSqrtQuadraticBinomial, evalWithPowers, Function.update_of_ne ha, Function.update_of_ne hb,
    Function.update_of_ne hc, K.pow_neg_one, K.pow_two]

/-- The branch cuts of `arctan(c x / √(a + b x²))`. -/
theorem branchCutsAreThin_arctan_sqrt (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (hcs : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) → env b + env c ^ 2 = 0)
    (hw : containsSubterm (.app1 .arctan (cTimesXOverSqrtQuadraticBinomial a b c x)) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .add (.int 1) (.pow (cTimesXOverSqrtQuadraticBinomial a b c x) (.int 2))] := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have val : ∀ (env : String → ℂ) (v : ℂ), env b + env c ^ 2 = 0 →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
        (.app1 .arctan (cTimesXOverSqrtQuadraticBinomial a b c x)) →
      env a ≠ 0 ∧ env a + env b * v ^ 2 ≠ 0 ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
          (.app2 .add (.int 1) (.pow (cTimesXOverSqrtQuadraticBinomial a b c x) (.int 2))) =
            env a * (env a + 0 * v ^ 2) * (env a * (env a + env b * v ^ 2))⁻¹ := by
    intro env v hq hd
    obtain ⟨r, hr, h2, h3⟩ := cTimesXOverSqrtQuadraticBinomial_defined_and_value ha hb hc v hd.1
    have h4 : 1 + (env c * v * r⁻¹) ^ 2 = env a * (r ^ 2)⁻¹ := by
      field_simp
      linear_combination h2 + v ^ 2 * hq
    have h5 : 1 + (env c * v * r⁻¹) ^ 2 ≠ 0 := by
      have := hd.2
      rw [h3] at this
      exact one_add_sq_ne this
    have h0 : env a ≠ 0 := fun h => h5 (by rw [h4, h, zero_mul])
    have h6 : env a + env b * v ^ 2 ≠ 0 := h2 ▸ pow_ne_zero 2 hr
    refine ⟨h0, h6, ?_⟩
    simp only [evalWithPowers, Int.cast_one, Int.cast_ofNat, K.pow_two, h3, h4, h2]
    field_simp
    ring
  refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane c (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc' t hF e he => ?_)
    fun env h0 hc' v hv e he => ?_
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨h0, hc'⟩ := List.forall_mem_cons.1 hc'
    have h0 : env c ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h0
    have hq := hcs env hc'
    have h1 := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hw).1 hv
    refine ⟨h1.mono fun v hv => definedWithPowers_one_add_sq hv.1, ?_⟩
    have ha' := (val env t hq h1.self_of_nhds).1
    have hb' : env b ≠ 0 := fun h => pow_ne_zero 2 h0 (by linear_combination hq - h)
    obtain ⟨f', hf⟩ := HasNonzeroDerivativeNear.quadratic_ratio (t := t) (a := env a) (b := 0) (c := env a)
      (d := env b) ha' ha' (by simpa using mul_ne_zero ha' hb')
      (h1.mono fun v hv => (val env v hq hv).2.1)
    refine ⟨f', (hf.and (nhdsWithin_le_nhds h1.eventually_nhds)).mono fun v hv =>
      ⟨hv.1.1.congr_of_eventuallyEq (hv.2.mono fun w hw => (val env w hq hw).2.2), hv.1.2⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    have h1 := (definedWithPowers_of_containsSubterm F hw).1 hv
    have hq := hcs env hc'
    obtain ⟨h2, h3, h4⟩ := val env v hq h1
    refine ⟨definedWithPowers_one_add_sq h1.1, ?_⟩
    have hb' : env b = 0 := by simpa [h0] using hq
    rw [h4, hb', mul_inv_cancel₀ (mul_ne_zero h2 (by simpa using h2))]
    exact Complex.one_mem_slitPlane

/-- The branch cuts of `arctan(√(a + b x²) / (c x))`. -/
theorem branchCutsAreThin_arctan_sqrt_inv (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (hcs : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) → env b + env c ^ 2 = 0)
    (hw : containsSubterm (.app1 .arctan (.pow (cTimesXOverSqrtQuadraticBinomial a b c x) (.int (-1)))) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .add (.int 1) (.pow (.pow (cTimesXOverSqrtQuadraticBinomial a b c x) (.int (-1))) (.int 2))] := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc' t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hq := hcs env hc'
  have h1 := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hw).1 hv
  refine ⟨h1.mono fun v hv => definedWithPowers_one_add_sq hv.1, ?_⟩
  have val : ∀ᶠ v in 𝓝 t, env a ≠ 0 ∧ env c ≠ 0 ∧ v ≠ 0 ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v)
        (.app2 .add (.int 1) (.pow (.pow (cTimesXOverSqrtQuadraticBinomial a b c x) (.int (-1))) (.int 2))) =
          env a * (env c ^ 2)⁻¹ * v ^ (-2 : ℂ) := h1.mono fun v hd => by
    obtain ⟨r, hr, h2, h3⟩ := cTimesXOverSqrtQuadraticBinomial_defined_and_value ha hb hc v hd.1.1
    have h4 : env c * v * r⁻¹ ≠ 0 := by
      have := hd.1.2.2
      simp only [h3, evalWithPowers, Expr.closed] at this
      exact K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using this)
    have h5 : env c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
    have h6 : v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h4)
    have h7 : 1 + (env c * v * r⁻¹)⁻¹ ^ 2 = env a * (env c ^ 2)⁻¹ * (v ^ 2)⁻¹ := by
      field_simp
      linear_combination h2 + v ^ 2 * hq
    have h8 : 1 + (env c * v * r⁻¹)⁻¹ ^ 2 ≠ 0 := by
      have := hd.2
      simp only [evalWithPowers, h3, Int.cast_neg, Int.cast_one, K.pow_neg_one] at this
      exact one_add_sq_ne this
    refine ⟨fun h => h8 (by rw [h7, h, zero_mul, zero_mul]), h5, h6, ?_⟩
    simp only [evalWithPowers, Int.cast_one, Int.cast_ofNat, Int.cast_neg, K.pow_two, K.pow_neg_one, h3, h7]
    rw [Complex.cpow_neg, Complex.cpow_ofNat]
  obtain ⟨ha', hc0, -, -⟩ := val.self_of_nhds
  obtain ⟨f', hf⟩ := ((HasNonzeroDerivativeNear.var t).pow (p := -2) (by norm_num) (val.mono fun v hv =>
    .inr ⟨hv.2.2.1, -2, by push_cast; rfl⟩)).const_mul
      (mul_ne_zero ha' (inv_ne_zero (pow_ne_zero 2 hc0)))
  exact ⟨f', (hf.and (nhdsWithin_le_nhds val.eventually_nhds)).mono fun v hv =>
    ⟨hv.1.1.congr_of_eventuallyEq (hv.2.mono fun w hw => hw.2.2.2), hv.1.2⟩⟩

theorem HalfIntegerPowerLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : HalfIntegerPowerLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let H := HalfIntegerPowerLaws.complex
  ⟨H.pow_three, H.pow_five, H.def_three, H.def_five⟩

theorem HalfIntegerPowerLaws.real_with_heads (E : HeadInterpretation ℝ) : HalfIntegerPowerLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  let H := HalfIntegerPowerLaws.real
  ⟨H.pow_three, H.pow_five, H.def_three, H.def_five⟩

theorem PositiveAddOneNonzeroLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : PositiveAddOneNonzeroLaws (complexAwayFromLogCut E) :=
  ⟨PositiveAddOneNonzeroLaws.complex.add_one_ne, PositiveAddOneNonzeroLaws.complex.odd_ne⟩

theorem PositiveAddOneNonzeroLaws.real_with_heads (E : HeadInterpretation ℝ) : PositiveAddOneNonzeroLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨PositiveAddOneNonzeroLaws.real.add_one_ne, PositiveAddOneNonzeroLaws.real.odd_ne⟩

/-- Where `arctanh(u)` is defined, both logarithms are off their cuts. -/
theorem InverseFunctionValueLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : InverseFunctionValueLaws (complexAwayFromLogCut E) :=
  let V := InverseFunctionValueLaws.complex
  ⟨V.sin_arcsin, V.cos_arcsin, V.cos_arccos, V.sin_arccos, V.sinh_arcsinh, V.cosh_arcsinh,
    fun u h => ⟨h.1, by rw [← sub_eq_add_neg]; exact h.2, (V.arctanh_ln u h).2.2⟩⟩

theorem InverseFunctionValueLaws.real_with_heads (E : HeadInterpretation ℝ) : InverseFunctionValueLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  let V := InverseFunctionValueLaws.real
  ⟨V.sin_arcsin, V.cos_arcsin, V.cos_arccos, V.sin_arccos, V.sinh_arcsinh, V.cosh_arcsinh,
    V.arctanh_ln⟩

end OSR.Toolkit
