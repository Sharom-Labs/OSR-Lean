module

public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Reduction formulas with `a + b csc (e + f x)`

The zeros of `a + b csc (e + f x)` are the zeros of `b + a sin (e + f x)`.  With `a² ≠ b²` they are
simple, and a square root of `a + b csc (e + f x)` is not defined around them
(`CosecantRadicandNonzeroLaw`).  With `a² = b²` they are double and isolated, and a rule can leave them out
(`excludedPointsAreIsolatedForAllExponents_cosecant_sum`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `a + b csc u` is not zero where `b + a sin u` is not. -/
theorem TrigAndExpLaws.add_mul_csc_ne_zero_of_sin (F : TrigAndExpLaws I) {a b u : 𝕜} (hs : I.sin u ≠ 0)
    (h : b + a * I.sin u ≠ 0) : a + b * I.fn .csc u ≠ 0 := fun h0 => h (by
  rw [F.csc_eq] at h0
  linear_combination I.sin u * h0 - b * mul_inv_cancel₀ hs)

/-- `a - b sin u` is not zero where `cos u` is not, if `a² = b²`. -/
theorem TrigAndExpLaws.add_mul_sin_ne_zero_of_sq_eq (F : TrigAndExpLaws I) {a b u : 𝕜} (hab : a ^ 2 = b ^ 2) (hb : b ≠ 0)
    (hc : I.cos u ≠ 0) : a + b * I.sin u ≠ 0 := fun h =>
  mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hc) (by
    linear_combination (a - b * I.sin u) * h - hab + b ^ 2 * F.sq u)

/-- The square root of `a + b csc (e + f x)` with `a² ≠ b²` is not defined around a zero. -/
structure CosecantRadicandNonzeroLaw (I : FieldInterpretation 𝕜) : Prop where
  ne_zero : ∀ a b e f t : 𝕜, f ≠ 0 → a ^ 2 - b ^ 2 ≠ 0 → I.sin (e + f * t) ≠ 0 →
    (∀ᶠ v in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * v)) 2) →
      a + b * I.fn .csc (e + f * t) ≠ 0

theorem CosecantRadicandNonzeroLaw.of [CompleteSpace 𝕜] (E : QuadraticRadicandNonzeroLaw I) (F : TrigAndExpLaws I)
    (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u) : CosecantRadicandNonzeroLaw I where
  ne_zero a b e f t hf hab hs h := by
    have hp : HasStrictDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasStrictDerivAt_id t).const_mul f).const_add e
    have hq : HasStrictDerivAt (fun v => I.sin (e + f * v)) (I.cos (e + f * t) * f) t :=
      (S _).comp t hp
    have hd : HasStrictDerivAt (fun v => a + b * (I.sin (e + f * v))⁻¹)
        (b * (-(I.sin (e + f * t) ^ 2)⁻¹ * (I.cos (e + f * t) * f))) t :=
      (((hasStrictDerivAt_inv hs).comp t hq).const_mul b).const_add a
    have he : ∀ v, a + b * I.fn .csc (e + f * v) = a + b * (I.sin (e + f * v))⁻¹ := fun v => by
      rw [F.csc_eq]
    rw [he]
    refine E.ne_zero (g := fun v => a + b * (I.sin (e + f * v))⁻¹) hd (fun h0 => ?_) (h.mono fun v hv => by rwa [he] at hv)
    have h1 : a + b * (I.sin (e + f * t))⁻¹ = 0 := h0
    have h2 : b + a * I.sin (e + f * t) = 0 := by
      linear_combination I.sin (e + f * t) * h1 - b * mul_inv_cancel₀ hs
    have h3 := F.sq (e + f * t)
    have hb : b ≠ 0 := fun hb => hab (by
      rw [hb] at h1 ⊢
      linear_combination a * h1)
    have hc : I.cos (e + f * t) ≠ 0 := fun hc => hab (by
      rw [hc] at h3
      linear_combination (a * I.sin (e + f * t) - b) * h2 - a ^ 2 * h3)
    exact mul_ne_zero hb (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hs)))
      (mul_ne_zero hc hf))

theorem CosecantRadicandNonzeroLaw.real : CosecantRadicandNonzeroLaw FieldInterpretation.real := .of .real .real hasStrictDerivAt_sin_real

theorem CosecantRadicandNonzeroLaw.complex : CosecantRadicandNonzeroLaw FieldInterpretation.complex :=
  .of .complex .complex hasStrictDerivAt_sin_complex

theorem CosecantRadicandNonzeroLaw.realWithHeads (E : HeadInterpretation ℝ) : CosecantRadicandNonzeroLaw (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨real.ne_zero⟩

theorem CosecantRadicandNonzeroLaw.complexWithHeads (E : HeadInterpretation ℂ) : CosecantRadicandNonzeroLaw (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨complex.ne_zero⟩

theorem excludedPointsAreIsolatedForAllExponents_cosecant_sum {cs : List Condition} {F : Expr} {a b c d : String}
    (C : TrigAndExpLaws I) (hc : c ≠ "x") (hd : d ≠ "x") (ha : a ≠ "x") (hb : b ≠ "x")
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env c ≠ 0 ∧ env b ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F
      [.app2 .add (.var c) (.app2 .mul (.var d) (.app1 .csc (linearInXWithCoefficients a b)))] := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨h1, h2⟩ := h env hcs
  filter_upwards [C.eventually_add_mul_sin_linear_ne_zero (env d) (env a) h1 h2 t, C.eventually_sin_linear_ne_zero (env a) h2 t]
    with v hv hs
  have hn := C.add_mul_csc_ne_zero_of_sin hs hv
  constructor
  · simp only [DefinedWithPowers, evalWithPowers, true_and, Function.update_self, Function.update_of_ne ha,
      Function.update_of_ne hb]
    exact C.csc_of _ hs
  · simpa only [evalWithPowers, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc, Function.update_of_ne hd]

end OSR.FractionalPower
