module

public import OSR.Toolkit.BranchCutLogarithm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # One integral at `arctan w` or `arctanh w`

`InterpretationLaws.substitutionHolds_of_hasStrictDerivAt_ne_zero` proves a rule `∫ F dx = c (∫ H dy)[y = g(x)]` from the values of the parts at one
point, for any `H`.  `CosineOfArctanLaws` and `CoshOfArctanhLaws` give `cos² (arctan w) = 1/(1 + w²)` and
`cosh² (arctanh w) = 1/(1 - w²)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x n : String}
  {cs : List Condition} {F G H g : Expr}

/-- The conditions as the simplified statement reads them. -/
theorem InterpretationLaws.allConditionsHold_of_conditions (L : InterpretationLaws I P) {env : String → 𝕜} :
    ∀ {cs : List Condition}, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs
  | [], _ => trivial
  | c :: _, h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), L.allConditionsHold_of_conditions fun d hd => h d (by simp [hd])⟩

theorem InterpretationLaws.substitutionHolds_of_hasStrictDerivAt_ne_zero [CompleteSpace 𝕜] (L : InterpretationLaws I P)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∃ (c : 𝕜) (y : 𝕜 → 𝕜),
      (∀ v, exprValue I P (Function.update env x v) g = y v) ∧ ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) → ∃ g' : 𝕜,
        TermIsDefined I P (Function.update env x t) g ∧ HasStrictDerivAt y g' t ∧ g' ≠ 0 ∧
        TermIsDefined I P (Function.update env x (y t)) H ∧
        exprValue I P (Function.update env x t) F =
          c * (exprValue I P (Function.update env x (y t)) H * g') ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          TermIsDefined I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x t) G ∧
          exprValue I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x t) G = c * Φ n (y t)) :
    SubstitutionHoldsForAllExponents I P x cs F G [(n, H)] [(n, g)] := by
  intro env hcs t hF
  obtain ⟨c, y, hy, h⟩ := h env (L.allConditionsHold_of_conditions hcs)
  have hy' : ∀ v, evalWithPowers I P (Function.update env x v) g = y v := fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (hy v)
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] x n v = y v := fun v => by simp [substitutedValueAtWithPowers, hy']
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  have h1 := hF'.eventually_nhds.mono fun v hv => h v hv
  obtain ⟨g', a1, a2, a3, a4, a5, a6⟩ := h t hF'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h1.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨h1.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      obtain ⟨-, b1, -⟩ := hv
      exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 b1
    · rw [hat, ← a2.map_nhds_eq a3]
      refine h1.mono fun v hv => ?_
      obtain ⟨-, -, -, -, b4, -⟩ := hv
      exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 b4
  · obtain ⟨-, -, -, -, -, -, b6⟩ := hv
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (b6 Φ).1
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t a2.hasDerivAt).const_mul c
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ H).1, ← a5, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1] at this
    refine this.congr_of_eventuallyEq (h1.mono fun v hv => ?_)
    obtain ⟨-, -, -, -, -, -, b6⟩ := hv
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (b6 Φ).2
end

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}

/-- The arctangent has a strict derivative, and its cosine is known. -/
structure CosineOfArctanLaws (I : FieldInterpretation 𝕜) : Prop extends ArctanDerivativeLaws I where
  cos : ∀ w, I.arctanDefined w → I.cos (I.arctan w) ^ 2 * (1 + w ^ 2) = 1

/-- The same for the hyperbolic tangent. -/
structure CoshOfArctanhLaws (I : FieldInterpretation 𝕜) : Prop extends InverseFunctionDerivativeLaws I where
  cosh : ∀ w, I.fnDefined .arctanh w → I.fn .cosh (I.fn .arctanh w) ^ 2 * (1 - w ^ 2) = 1

theorem CosineOfArctanLaws.hasStrictDerivAt_arctan (C : CosineOfArctanLaws I) {w : 𝕜} (h : I.arctanDefined w) :
    HasStrictDerivAt I.arctan (1 + w ^ 2)⁻¹ w := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((C.nhds w h).mono fun v hv => C.arctan v hv) ?_
  exact ((continuous_const.add (continuous_pow 2)).continuousAt).inv₀ (C.ne w h)

theorem CoshOfArctanhLaws.hasStrictDerivAt_arctanh (C : CoshOfArctanhLaws I) {w : 𝕜} (h : I.fnDefined .arctanh w) :
    HasStrictDerivAt (I.fn .arctanh) (1 - w ^ 2)⁻¹ w := by
  refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((C.arctanh_nhds w h).mono fun v hv => C.arctanh v hv) ?_
  exact ((continuous_const.sub (continuous_pow 2)).continuousAt).inv₀ (C.arctanh_ne w h)

/-- Where `z^(-1)` has a value, `z ≠ 0`. -/
theorem InterpretationLaws.ne_zero_of_pow_neg_one_defined {P : PowerExtension I} (L : InterpretationLaws I P) {z : 𝕜}
    (h : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) : z ≠ 0 := by
  rcases h with ⟨n, hn, h⟩ | h
  · rw [toInt?_neg_one] at hn
    exact h (by simp at hn; omega)
  · exact L.pow.ne_zero _ _ h

theorem InterpretationLaws.pow_two_defined {P : PowerExtension I} (L : InterpretationLaws I P) (z : 𝕜) :
    ((∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z 2) ↔ True := by
  exact iff_true_intro (.inl ⟨2, by simp, by omega⟩)

theorem InterpretationLaws.pow_neg_one_defined {P : PowerExtension I} (L : InterpretationLaws I P) (z : 𝕜) :
    ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) ↔ z ≠ 0 :=
  ⟨L.ne_zero_of_pow_neg_one_defined, fun h => .inl ⟨-1, toInt?_neg_one I, fun _ => h⟩⟩

/-- The derivative of `(a + b x)⁻¹`. -/
theorem hasStrictDerivAt_affine_inv {a b x : 𝕜} (h : a + b * x ≠ 0) :
    HasStrictDerivAt (fun x => (a + b * x)⁻¹) (-((a + b * x) ^ 2)⁻¹ * b) x :=
  HasStrictDerivAt.comp x (hasStrictDerivAt_inv h) (hasStrictDerivAt_affine a b x)

theorem CosineOfArctanLaws.sec_arctan_sq (C : CosineOfArctanLaws I) (A : TrigAndExpLaws I) {w : 𝕜} (h : I.arctanDefined w) :
    I.fnDefined .sec (I.arctan w) ∧ I.fn .sec (I.arctan w) ^ 2 = 1 + w ^ 2 := by
  have h1 := C.cos w h
  have h2 : I.cos (I.arctan w) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  refine ⟨A.sec_of _ h2, ?_⟩
  rw [A.sec_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h1

theorem CosineOfArctanLaws.csc_arctan_inv_sq (C : CosineOfArctanLaws I) (A : TrigAndExpLaws I) {w : 𝕜} (h : I.arctanDefined w⁻¹)
    (h0 : w ≠ 0) : I.fnDefined .csc (I.arctan w⁻¹) ∧ I.fn .csc (I.arctan w⁻¹) ^ 2 = 1 + w ^ 2 := by
  have h1 := C.cos _ h
  have h3 := A.sq (I.arctan w⁻¹)
  have h4 : I.sin (I.arctan w⁻¹) ^ 2 * (1 + w ^ 2) = 1 := by
    have h5 : I.cos (I.arctan w⁻¹) ^ 2 * (w ^ 2 + 1) = w ^ 2 := by
      have h6 : w⁻¹ ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      linear_combination w ^ 2 * h1 - I.cos (I.arctan w⁻¹) ^ 2 * h6
    linear_combination (1 + w ^ 2) * h3 - h5
  have h2 : I.sin (I.arctan w⁻¹) ≠ 0 := fun h0 => by rw [h0] at h4; simp at h4
  refine ⟨A.csc_of _ h2, ?_⟩
  rw [A.csc_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h4

theorem CoshOfArctanhLaws.sech_arctanh_sq (C : CoshOfArctanhLaws I) (A : TrigAndExpLaws I) {w : 𝕜} (h : I.fnDefined .arctanh w) :
    I.fnDefined .sech (I.fn .arctanh w) ∧ I.fn .sech (I.fn .arctanh w) ^ 2 = 1 - w ^ 2 := by
  have h1 := C.cosh w h
  have h2 : I.fn .cosh (I.fn .arctanh w) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  refine ⟨A.sech_of _ h2, ?_⟩
  rw [A.sech_eq, inv_pow]
  exact inv_eq_of_mul_eq_one_right h1

theorem CoshOfArctanhLaws.csch_arctanh_inv_sq (C : CoshOfArctanhLaws I) (A : TrigAndExpLaws I) {w : 𝕜}
    (h : I.fnDefined .arctanh w⁻¹) (h0 : w ≠ 0) :
    I.fnDefined .csch (I.fn .arctanh w⁻¹) ∧
      -1 * I.fn .csch (I.fn .arctanh w⁻¹) ^ 2 = 1 - w ^ 2 := by
  have h1 := C.cosh _ h
  have h3 := A.hsq (I.fn .arctanh w⁻¹)
  have h4 : I.fn .sinh (I.fn .arctanh w⁻¹) ^ 2 * (w ^ 2 - 1) = 1 := by
    have h5 : I.fn .cosh (I.fn .arctanh w⁻¹) ^ 2 * (w ^ 2 - 1) = w ^ 2 := by
      have h6 : w⁻¹ ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      linear_combination w ^ 2 * h1 + I.fn .cosh (I.fn .arctanh w⁻¹) ^ 2 * h6
    linear_combination h5 - (w ^ 2 - 1) * h3
  have h2 : I.fn .sinh (I.fn .arctanh w⁻¹) ≠ 0 := fun h0 => by rw [h0] at h4; simp at h4
  refine ⟨A.csch_of _ h2, ?_⟩
  rw [A.csch_eq, inv_pow, inv_eq_of_mul_eq_one_right h4]
  ring
end

theorem CosineOfArctanLaws.realWithHeads (E : HeadInterpretation ℝ) : CosineOfArctanLaws (FieldInterpretation.real.withHeadInterpretation E) where
  toArctanDerivativeLaws := ArctanDerivativeLaws.real_with_heads E
  cos w _ := by
    change Real.cos (Real.arctan w) ^ 2 * (1 + w ^ 2) = 1
    rw [Real.cos_sq_arctan]
    have : 1 + w ^ 2 ≠ 0 := by positivity
    field_simp

theorem CosineOfArctanLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : CosineOfArctanLaws (complexAwayFromLogCut E) where
  toArctanDerivativeLaws := ArctanDerivativeLaws.complex_away_from_log_cut E
  cos w h := by
    change Complex.cos (ComplexFunctions.arctan w) ^ 2 * (1 + w ^ 2) = 1
    have h0 : 1 + w ^ 2 ≠ 0 := (ArctanDerivativeLaws.complex_away_from_log_cut E).ne w h
    have h1 : w ≠ Complex.I := fun h => h0 (by rw [h, Complex.I_sq]; ring)
    have h2 : w ≠ -Complex.I := fun h => h0 (by rw [h, neg_sq, Complex.I_sq]; ring)
    have h3 := ComplexFunctions.tan_arctan h1 h2
    have h4 : Complex.cos (ComplexFunctions.arctan w) ≠ 0 := fun h => by
      rw [Complex.tan_eq_sin_div_cos, h, div_zero] at h3
      rw [← h3] at h
      simp [ComplexFunctions.arctan_zero] at h
    rw [Complex.tan_eq_sin_div_cos, div_eq_iff h4] at h3
    have h5 := Complex.sin_sq_add_cos_sq (ComplexFunctions.arctan w)
    rw [h3] at h5
    linear_combination h5

theorem CoshOfArctanhLaws.realWithHeads (E : HeadInterpretation ℝ) : CoshOfArctanhLaws (FieldInterpretation.real.withHeadInterpretation E) where
  toInverseFunctionDerivativeLaws := InverseFunctionDerivativeLaws.real_with_heads E
  cosh w h := by
    change Real.cosh (Real.artanh w) ^ 2 * (1 - w ^ 2) = 1
    have h3 := Real.tanh_artanh h
    have h4 := (Real.cosh_pos (Real.artanh w)).ne'
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff h4] at h3
    have h5 := Real.cosh_sq (Real.artanh w)
    rw [h3] at h5
    linear_combination h5

theorem CoshOfArctanhLaws.complexWithHeads (E : HeadInterpretation ℂ) : CoshOfArctanhLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  toInverseFunctionDerivativeLaws := InverseFunctionDerivativeLaws.complex_with_heads E
  cosh w h := by
    change Complex.cosh (ComplexFunctions.arctanh w) ^ 2 * (1 - w ^ 2) = 1
    have h1 : 1 + w ≠ 0 := Complex.slitPlane_ne_zero h.1
    have h2 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero h.2
    have e : Complex.exp (2 * ComplexFunctions.arctanh w) = (1 + w) / (1 - w) := by
      rw [ComplexFunctions.arctanh, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub, Complex.exp_log h1,
        Complex.exp_log h2]
    have e1 : Complex.cosh (ComplexFunctions.arctanh w) ^ 2 * 4 =
        Complex.exp (2 * ComplexFunctions.arctanh w) + 2 + (Complex.exp (2 * ComplexFunctions.arctanh w))⁻¹ := by
      rw [Complex.cosh, two_mul, Complex.exp_add, Complex.exp_neg]
      have := Complex.exp_ne_zero (ComplexFunctions.arctanh w)
      field_simp
      ring
    rw [e] at e1
    have e2 : Complex.cosh (ComplexFunctions.arctanh w) ^ 2 =
        ((1 + w) / (1 - w) + 2 + ((1 + w) / (1 - w))⁻¹) / 4 := by rw [← e1]; ring
    rw [e2]
    field_simp
    ring

end OSR.Toolkit
