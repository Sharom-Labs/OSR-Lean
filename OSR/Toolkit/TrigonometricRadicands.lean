module

public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Square roots of `a + b sin (c + d x)` near a point, for both domains

Where the square root of `f` is defined around a point `t`, `f t` is not zero, if `f' t ≠ 0`
wherever `f t = 0` (`InterpretationLawsNearPoint.radicand`).  So a rule may divide by such a square root.  Here `f` is
`a + b T(c + d x)` for a trigonometric function `T`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The laws near a point, with strict derivatives of the sine and the cosine. -/
structure TrigLawsNearPoint (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop extends InterpretationLawsNearPoint I P where
  strict_sin : ∀ u, HasStrictDerivAt I.sin (I.cos u) u
  strict_cos : ∀ u, HasStrictDerivAt I.cos (-I.sin u) u

theorem TrigLawsNearPoint.real : TrigLawsNearPoint FieldInterpretation.real PowerExtension.real :=
  ⟨InterpretationLawsNearPoint.real, Real.hasStrictDerivAt_sin, Real.hasStrictDerivAt_cos⟩

theorem TrigLawsNearPoint.complex : TrigLawsNearPoint FieldInterpretation.complex PowerExtension.complex :=
  ⟨InterpretationLawsNearPoint.complex, Complex.hasStrictDerivAt_sin, Complex.hasStrictDerivAt_cos⟩

theorem TrigLawsNearPoint.realWithHeads (E : HeadInterpretation ℝ) : TrigLawsNearPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨InterpretationLawsNearPoint.realWithHeads E, Real.hasStrictDerivAt_sin, Real.hasStrictDerivAt_cos⟩

theorem TrigLawsNearPoint.complexWithHeads (E : HeadInterpretation ℂ) :
    TrigLawsNearPoint (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) :=
  ⟨InterpretationLawsNearPoint.complexWithHeads E, Complex.hasStrictDerivAt_sin, Complex.hasStrictDerivAt_cos⟩

namespace TrigLawsNearPoint

variable (L : TrigLawsNearPoint I P) {a b c d t : 𝕜}
include L

private theorem add_mul_comp_linear_ne_zero {T : 𝕜 → 𝕜} {T' : 𝕜} (hT : HasStrictDerivAt T T' (c + d * t))
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * T (c + d * y)) 2)
    (h0 : d ≠ 0 ∨ a + b * T c ≠ 0) (h : a + b * T (c + d * t) = 0 → b ≠ 0 → T' ≠ 0)
    (hb : b = 0 → a ≠ 0) : a + b * T (c + d * t) ≠ 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simpa using h0
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using hb rfl
  have hl : HasStrictDerivAt (fun y => c + d * y) d t := by
    simpa using ((hasStrictDerivAt_id t).const_mul d).const_add c
  exact L.radicand (fun y => a + b * T (c + d * y)) _ t
    (((hT.comp t hl).const_mul b).const_add a) hd fun h1 =>
    mul_ne_zero hb0 (mul_ne_zero (h h1 hb0) hd0)

theorem add_mul_sin_linear_ne_zero (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * I.sin (c + d * y)) 2)
    (h : a ^ 2 - b ^ 2 ≠ 0) (h0 : d ≠ 0 ∨ a + b * I.sin c ≠ 0) :
    a + b * I.sin (c + d * t) ≠ 0 := by
  refine L.add_mul_comp_linear_ne_zero (L.strict_sin _) hd h0 (fun h1 hb h2 => h ?_) fun hb ha => h (by simp [ha, hb])
  have h3 := L.fn.sq (c + d * t)
  rw [h2] at h3
  linear_combination (a - b * I.sin (c + d * t)) * h1 + b ^ 2 * h3

theorem cos_factor_ne_zero (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * I.cos (c + d * y)) 2)
    (h : a ^ 2 - b ^ 2 ≠ 0) (h0 : d ≠ 0 ∨ a + b * I.cos c ≠ 0) :
    a + b * I.cos (c + d * t) ≠ 0 := by
  refine L.add_mul_comp_linear_ne_zero (L.strict_cos _) hd h0 (fun h1 hb h2 => h ?_) fun hb ha => h (by simp [ha, hb])
  have h3 := L.fn.sq (c + d * t)
  rw [neg_eq_zero.1 h2] at h3
  linear_combination (a - b * I.cos (c + d * t)) * h1 + b ^ 2 * h3

theorem add_mul_csc_linear_ne_zero (hs : I.fnDefined .csc (c + d * t))
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * I.fn .csc (c + d * y)) 2)
    (h : a ^ 2 - b ^ 2 ≠ 0) (h0 : d ≠ 0 ∨ a + b * I.fn .csc c ≠ 0) :
    a + b * I.fn .csc (c + d * t) ≠ 0 := by
  have hs0 := L.fn.csc_ne _ hs
  have hT := (hasStrictDerivAt_inv hs0).comp _ (L.strict_sin (c + d * t))
  rw [show Inv.inv ∘ I.sin = I.fn .csc from (funext L.fn.csc_eq).symm] at hT
  refine L.add_mul_comp_linear_ne_zero hT hd h0 (fun h1 hb h2 => h ?_) fun hb ha => h (by simp [ha, hb])
  have h4 : I.cos (c + d * t) = 0 := by simpa [hs0] using h2
  have h3 := L.fn.sq (c + d * t)
  rw [L.fn.csc_eq] at h1
  rw [h4] at h3
  generalize I.sin (c + d * t) = s at *
  field_simp at h1
  linear_combination (a * s - b) * h1 - a ^ 2 * h3

theorem add_mul_sec_linear_ne_zero (hs : I.fnDefined .sec (c + d * t))
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * I.fn .sec (c + d * y)) 2)
    (h : a ^ 2 - b ^ 2 ≠ 0) (h0 : d ≠ 0 ∨ a + b * I.fn .sec c ≠ 0) :
    a + b * I.fn .sec (c + d * t) ≠ 0 := by
  have hs0 := L.fn.sec_ne _ hs
  have hT := (hasStrictDerivAt_inv hs0).comp _ (L.strict_cos (c + d * t))
  rw [show Inv.inv ∘ I.cos = I.fn .sec from (funext L.fn.sec_eq).symm] at hT
  refine L.add_mul_comp_linear_ne_zero hT hd h0 (fun h1 hb h2 => h ?_) fun hb ha => h (by simp [ha, hb])
  have h4 : I.sin (c + d * t) = 0 := by simpa [hs0] using h2
  have h3 := L.fn.sq (c + d * t)
  rw [L.fn.sec_eq] at h1
  rw [h4] at h3
  generalize I.cos (c + d * t) = s at *
  field_simp at h1
  linear_combination (a * s - b) * h1 - a ^ 2 * h3

/-- The derivative of the tangent has no zero, so `a ≠ 0` or `b ≠ 0` is enough. -/
theorem add_mul_tan_linear_ne_zero (hs : I.tanDefined (c + d * t))
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (a + b * I.tan (c + d * y)) 2)
    (h : b = 0 → a ≠ 0) (h0 : d ≠ 0 ∨ a + b * I.tan c ≠ 0) :
    a + b * I.tan (c + d * t) ≠ 0 := by
  have hs0 := L.fn.tan_ne _ hs
  have hT := (L.strict_sin (c + d * t)).mul
    ((hasStrictDerivAt_inv hs0).comp _ (L.strict_cos (c + d * t)))
  rw [show (I.sin * (Inv.inv ∘ I.cos)) = I.tan from (funext L.fn.tan_eq).symm] at hT
  refine L.add_mul_comp_linear_ne_zero hT hd h0 (fun _ _ h2 => ?_) h
  have h3 := L.fn.sq (c + d * t)
  simp only [Function.comp_apply] at h2
  generalize I.cos (c + d * t) = u at *
  generalize I.sin (c + d * t) = s at *
  field_simp at h2
  exact one_ne_zero (α := 𝕜) (by linear_combination h2 - h3)

end TrigLawsNearPoint

end OSR.Toolkit
