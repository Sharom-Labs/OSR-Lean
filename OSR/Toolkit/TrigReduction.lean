module

public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.RootLeaves

@[expose] public section

/-!
# Rules for the trigonometric functions

What the proofs from `InterpretationLaws.reduction_holds` need for sines and cosines, and for rules whose result has no
integral.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem TrigAndExpLaws.cos_sq_eq (F : TrigAndExpLaws I) (u : 𝕜) : I.cos u ^ 2 = 1 - I.sin u ^ 2 := by
  linear_combination F.sq u

theorem TrigAndExpLaws.sec_ne_zero (F : TrigAndExpLaws I) {u : 𝕜} (h : I.fnDefined .sec u) : I.fn .sec u ≠ 0 := by
  rw [F.sec_eq]; exact inv_ne_zero (F.sec_ne u h)

theorem TrigAndExpLaws.csc_ne_zero (F : TrigAndExpLaws I) {u : 𝕜} (h : I.fnDefined .csc u) : I.fn .csc u ≠ 0 := by
  rw [F.csc_eq]; exact inv_ne_zero (F.csc_ne u h)

theorem TrigAndExpLaws.tan_eq_sin_mul_sec (F : TrigAndExpLaws I) (u : 𝕜) : I.tan u = I.sin u * I.fn .sec u := by
  rw [F.tan_eq, F.sec_eq]

theorem TrigAndExpLaws.cot_csc (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .cot u = I.cos u * I.fn .csc u := by
  rw [F.cot_eq, F.csc_eq]

theorem TrigAndExpLaws.cos_eq_inv_sec (F : TrigAndExpLaws I) (u : 𝕜) : I.cos u = (I.fn .sec u)⁻¹ := by
  rw [F.sec_eq, inv_inv]

theorem TrigAndExpLaws.sin_csc (F : TrigAndExpLaws I) (u : 𝕜) : I.sin u = (I.fn .csc u)⁻¹ := by
  rw [F.csc_eq, inv_inv]

theorem TrigAndExpLaws.sin_sq_eq_one_sub_inv_sec_sq (F : TrigAndExpLaws I) (u : 𝕜) : I.sin u ^ 2 = 1 - (I.fn .sec u)⁻¹ ^ 2 := by
  rw [F.sec_eq, inv_inv]; linear_combination F.sq u

theorem TrigAndExpLaws.cos_sq_eq_one_sub_inv_csc_sq (F : TrigAndExpLaws I) (u : 𝕜) : I.cos u ^ 2 = 1 - (I.fn .csc u)⁻¹ ^ 2 := by
  rw [F.csc_eq, inv_inv]; linear_combination F.sq u

theorem TrigAndExpLaws.tan_sq_eq_inv_cos_sq_sub_one (F : TrigAndExpLaws I) {u : 𝕜} (h : I.cos u ≠ 0) :
    I.tan u ^ 2 = (I.cos u)⁻¹ ^ 2 - 1 := by
  rw [F.tan_eq]; field_simp; linear_combination F.sq u

theorem TrigAndExpLaws.cot_sq_eq_inv_sin_sq_sub_one (F : TrigAndExpLaws I) {u : 𝕜} (h : I.sin u ≠ 0) :
    I.fn .cot u ^ 2 = (I.sin u)⁻¹ ^ 2 - 1 := by
  rw [F.cot_eq]; field_simp; linear_combination F.sq u

theorem TrigAndExpLaws.tan_sq_sec (F : TrigAndExpLaws I) {u : 𝕜} (h : I.cos u ≠ 0) :
    I.tan u ^ 2 = I.fn .sec u ^ 2 - 1 := by
  rw [F.tan_sq_eq_inv_cos_sq_sub_one h, F.sec_eq]

theorem TrigAndExpLaws.cot_sq_eq_csc_sq_sub_one (F : TrigAndExpLaws I) {u : 𝕜} (h : I.sin u ≠ 0) :
    I.fn .cot u ^ 2 = I.fn .csc u ^ 2 - 1 := by
  rw [F.cot_sq_eq_inv_sin_sq_sub_one h, F.csc_eq]

theorem TrigAndExpLaws.cot_eq_inv_tan (F : TrigAndExpLaws I) (u : 𝕜) : I.fn .cot u = (I.tan u)⁻¹ := by
  rw [F.tan_eq, F.cot_eq, mul_inv, inv_inv, mul_comm]

theorem TrigAndExpLaws.sin_ne_zero_of_tan_ne_zero (F : TrigAndExpLaws I) {u : 𝕜} (h : I.tan u ≠ 0) : I.sin u ≠ 0 :=
  left_ne_zero_of_mul (F.tan_eq u ▸ h)

theorem TrigAndExpLaws.cos_ne_zero_of_cot_ne_zero (F : TrigAndExpLaws I) {u : 𝕜} (h : I.fn .cot u ≠ 0) : I.cos u ≠ 0 :=
  left_ne_zero_of_mul (F.cot_eq u ▸ h)

/-- `b + a sin u` is not zero where `a + b csc u` is not. -/
theorem TrigAndExpLaws.add_mul_sin_ne_zero_of_csc (F : TrigAndExpLaws I) {a b u : 𝕜} (hs : I.sin u ≠ 0)
    (h : a + b * I.fn .csc u ≠ 0) : b + a * I.sin u ≠ 0 := fun h0 => h (by
  rw [F.csc_eq]
  linear_combination (I.sin u)⁻¹ * h0 - a * mul_inv_cancel₀ hs)

/-- `b + a cos u` is not zero where `a + b sec u` is not. -/
theorem TrigAndExpLaws.add_mul_cos_ne_zero_of_sec (F : TrigAndExpLaws I) {a b u : 𝕜} (hs : I.cos u ≠ 0)
    (h : a + b * I.fn .sec u ≠ 0) : b + a * I.cos u ≠ 0 := fun h0 => h (by
  rw [F.sec_eq]
  linear_combination (I.cos u)⁻¹ * h0 - a * mul_inv_cancel₀ hs)

/-- Where the square root of `g` is defined near `t`, `g` has no simple zero at `t`: near such a
zero it takes every small value. -/
theorem _root_.OSR.Toolkit.QuadraticRadicandNonzeroLaw.ne_zero [CompleteSpace 𝕜] (E : Toolkit.QuadraticRadicandNonzeroLaw I) {g : 𝕜 → 𝕜} {g' t : 𝕜}
    (hg : HasStrictDerivAt g g' t) (h' : g t = 0 → g' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (g v) 2) : g t ≠ 0 := fun h0 => by
  have h1 : ∀ᶠ w in 𝓝 (g t), I.rootDefined w 2 := by
    rw [← hg.map_nhds_eq (h' h0)]
    exact h
  rw [h0] at h1
  exact E.quadratic 0 1 0 0 (h1.mono fun v hv => by simpa using hv) (by simp) (by simp)

/-- The square root of `a + b sin (e + f x)` with `a² ≠ b²` is not defined around a zero. -/
structure SineRadicandNonzeroLaw (I : FieldInterpretation 𝕜) : Prop where
  ne_zero : ∀ a b e f t : 𝕜, f ≠ 0 → a ^ 2 - b ^ 2 ≠ 0 →
    (∀ᶠ v in 𝓝 t, I.rootDefined (a + b * I.sin (e + f * v)) 2) → a + b * I.sin (e + f * t) ≠ 0

theorem SineRadicandNonzeroLaw.of [CompleteSpace 𝕜] (E : Toolkit.QuadraticRadicandNonzeroLaw I) (F : TrigAndExpLaws I)
    (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u) : SineRadicandNonzeroLaw I where
  ne_zero a b e f t hf hab h := by
    have hp : HasStrictDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasStrictDerivAt_id t).const_mul f).const_add e
    have hg : HasStrictDerivAt (fun v => a + b * I.sin (e + f * v)) (b * (I.cos (e + f * t) * f)) t :=
      (((S _).comp t hp).const_mul b).const_add a
    refine E.ne_zero (g := fun v => a + b * I.sin (e + f * v)) hg (fun h0 => ?_) h
    have h1 : a + b * I.sin (e + f * t) = 0 := h0
    refine mul_ne_zero (fun hb => hab ?_) (mul_ne_zero (fun hc => hab ?_) hf)
    · rw [hb] at h1 ⊢
      linear_combination a * h1
    · have := F.sq (e + f * t)
      rw [hc] at this
      linear_combination (a - b * I.sin (e + f * t)) * h1 + b ^ 2 * this

theorem hasStrictDerivAt_sin_real (u : ℝ) : HasStrictDerivAt FieldInterpretation.real.sin (FieldInterpretation.real.cos u) u :=
  Real.hasStrictDerivAt_sin u

theorem hasStrictDerivAt_sin_complex (u : ℂ) :
    HasStrictDerivAt FieldInterpretation.complex.sin (FieldInterpretation.complex.cos u) u :=
  Complex.hasStrictDerivAt_sin u

theorem SineRadicandNonzeroLaw.real : SineRadicandNonzeroLaw FieldInterpretation.real := .of .real .real hasStrictDerivAt_sin_real

theorem SineRadicandNonzeroLaw.complex : SineRadicandNonzeroLaw FieldInterpretation.complex :=
  .of .complex .complex hasStrictDerivAt_sin_complex

theorem SineRadicandNonzeroLaw.realWithHeads (E : HeadInterpretation ℝ) : SineRadicandNonzeroLaw (FieldInterpretation.real.withHeadInterpretation E) := ⟨real.ne_zero⟩

theorem SineRadicandNonzeroLaw.complexWithHeads (E : HeadInterpretation ℂ) : SineRadicandNonzeroLaw (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨complex.ne_zero⟩

/-- A result without an integral. -/
theorem ReductionHoldsForAllExponents.antiderivative_holds_of_no_integrals {x : String} {cs : List Condition} {F G : Expr}
    (h : ReductionHoldsForAllExponents I P x cs F G []) : AntiderivativeHoldsForAllExponents I P x cs F G := by
  intro env hc t hF
  have := (h env hc t hF).2 (fun _ _ => 0) (by simp)
  simpa [assignmentWithIntegralValues] using this

section Excluded

open OSR.Toolkit

variable {cs : List Condition} {F G : Expr} {ints : List (String × Expr)} {a b c d : String}

/-- The integrand away from the zeros of `e`, written with an inverse for `InterpretationLaws.reduction_holds`. -/
theorem ReductionHoldsForAllExponents.holds_away_from_excluded_expression [CharZero 𝕜] {x : String} (e : Expr)
    (h : ReductionHoldsForAllExponents I P x cs
      (.app2 .add (.app2 .mul (.int 0) (.pow e (.int (-1)))) F) G ints) :
    ReductionHoldsForAllExponents I P x cs (undefinedAtZerosOf F [e]) G ints := by
  intro env hc t hF
  have he : ∀ A, evalWithPowers I P A (undefinedAtZerosOf F [e]) =
      evalWithPowers I P A (.app2 .add (.app2 .mul (.int 0) (.pow e (.int (-1)))) F) := fun A => by
    rw [evalWithPowers_excludedExpressionsNonzero, evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, Int.cast_zero, zero_mul, zero_add]
  rw [he]
  refine h env hc t (hF.mono fun v hv => ?_)
  obtain ⟨h1, h2⟩ := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hv
  have h3 := h2 e (List.mem_singleton_self _)
  exact ⟨⟨trivial, definedWithPowers_inv e h3.1 h3.2⟩, h1⟩

/-- `a + b x` -/
abbrev linearInXWithCoefficients (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

theorem hasDerivAt_const_add_const_mul (e f t : 𝕜) : HasDerivAt (fun v => e + f * v) f t := by
  simpa using ((hasDerivAt_id' t).const_mul f).const_add e

theorem TrigAndExpLaws.eventually_cos_linear_ne_zero (C : TrigAndExpLaws I) (e : 𝕜) {f : 𝕜} (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, I.cos (e + f * v) ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt ((C.cos _).comp t (hasDerivAt_const_add_const_mul e f t)) fun h =>
    mul_ne_zero (neg_ne_zero.2 fun hs => by
      have := C.sq (e + f * t)
      simp [show I.cos (e + f * t) = 0 from h, hs] at this) hf

theorem TrigAndExpLaws.eventually_sin_linear_ne_zero (C : TrigAndExpLaws I) (e : 𝕜) {f : 𝕜} (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, I.sin (e + f * v) ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt ((C.sin _).comp t (hasDerivAt_const_add_const_mul e f t)) fun h =>
    mul_ne_zero (fun hs => by
      have := C.sq (e + f * t)
      simp [show I.sin (e + f * t) = 0 from h, hs] at this) hf

/-- The zeros of `a + b sin (e + f x)` are isolated, the double ones for `a² = b²` too. -/
theorem TrigAndExpLaws.eventually_add_mul_sin_linear_ne_zero (C : TrigAndExpLaws I) (a e : 𝕜) {b f : 𝕜} (hb : b ≠ 0) (hf : f ≠ 0)
    (t : 𝕜) : ∀ᶠ v in 𝓝[≠] t, a + b * I.sin (e + f * v) ≠ 0 := by
  by_cases hab : a ^ 2 = b ^ 2
  · refine (C.eventually_cos_linear_ne_zero e hf t).mono fun v hv h => hv ?_
    have := C.sq (e + f * v)
    refine pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (pow_ne_zero 2 hb) ?_)
    linear_combination b ^ 2 * this - (b * I.sin (e + f * v) - a) * h - hab
  · refine eventually_ne_zero_of_hasDerivAt
      ((((C.sin _).comp t (hasDerivAt_const_add_const_mul e f t)).const_mul b).const_add a) fun h =>
        mul_ne_zero hb (mul_ne_zero (fun hc => hab ?_) hf)
    have := C.sq (e + f * t)
    have h' : a + b * I.sin (e + f * t) = 0 := h
    rw [hc] at this
    linear_combination (a - b * I.sin (e + f * t)) * h' + b ^ 2 * this

theorem excludedPointsAreIsolatedForAllExponents_sin (C : TrigAndExpLaws I) (ha : a ≠ "x") (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [.app1 .sin (linearInXWithCoefficients a b)] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.eventually_sin_linear_ne_zero (env a) (h env hc) t).mono fun v hv => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]

theorem excludedPointsAreIsolatedForAllExponents_cos (C : TrigAndExpLaws I) (ha : a ≠ "x") (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [.app1 .cos (linearInXWithCoefficients a b)] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.eventually_cos_linear_ne_zero (env a) (h env hc) t).mono fun v hv => ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]

theorem excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (C : TrigAndExpLaws I) (hc : c ≠ "x") (hd : d ≠ "x") (ha : a ≠ "x")
    (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env d ≠ 0 ∧ env b ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F
      [.app2 .add (.var c) (.app2 .mul (.var d) (.app1 .sin (linearInXWithCoefficients a b)))] := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  refine (C.eventually_add_mul_sin_linear_ne_zero (env c) (env a) (h env hcs).1 (h env hcs).2 t).mono fun v hv =>
    ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
    Function.update_of_ne hc, Function.update_of_ne hd]

end Excluded

end OSR.FractionalPower
