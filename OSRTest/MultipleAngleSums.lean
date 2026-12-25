module

public import OSR.Rubi.Chapter04.Section04_01_13.ProofsRules005To024WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.WithExt

@[expose] public section

/-!
# The sums over multiple angles: worked and must-fail tests, and a rule with such a sum

* `exponent_zero`: `osr1#multiple_angle_sum[0, 0, z, 0]` is 1, so 0^0 is 1 in it.
* `square_of_cosine`: `osr1#multiple_angle_sum[0, 1, z, 2]` is `(1 + cos(2 z))/2`.
* `product_of_cosines`: `osr1#multiple_angle_product_sum[y, 1, z, 1]` is
  `(cos(y + z) + cos(y - z))/2`.
* `negative_exponent_not_defined`, `half_exponent_not_defined`: must fail for `p = -1` and for
  `p = 1/2`.
* `product_half_exponent_not_defined`: must fail for the exponent `m = 1/2` of the product.
* `square_of_sine`: RUBI 4.1.13 #5 with `n = 2` in plain Mathlib terms:
  `∫ sin(x^2)^2 dx = ∫ (1 - cos(2 x^2))/2 dx`.
-/

namespace OSRTest.MultipleAngleSums

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

theorem exponent_zero (z : ℝ) : multipleAngleSumValue Real.cos 0 0 z 0 = 1 := by
  have h := multiple_angle_sum_value_natCast is_cosine_real 0 0 z 0
  rw [Nat.cast_zero] at h
  rw [h, pow_zero]

theorem square_of_cosine (z : ℝ) :
    multipleAngleSumValue Real.cos 0 1 z 2 = (1 + Real.cos (2 * z)) / 2 := by
  have h := multiple_angle_sum_value_natCast is_cosine_real 0 1 z 2
  rw [Nat.cast_ofNat] at h
  rw [h, Real.cos_two_mul]
  ring

theorem product_of_cosines (y z : ℝ) : multipleAngleProductSumValue Real.cos y 1 z 1 =
    (Real.cos (y + z) + Real.cos (y - z)) / 2 := by
  have h := multiple_angle_product_sum_value_natCast is_cosine_real y z 1 1
  rw [Nat.cast_one] at h
  rw [h, Real.cos_add, Real.cos_sub]
  ring

variable {E : HeadInterpretation ℝ}

/-- `1/2` is no natural number. -/
theorem not_exists_nat_eq_half : ¬ ∃ m : ℕ, (m : ℝ) = 1 / 2 := by
  rintro ⟨m, hm⟩
  have h₁ : ((2 * m : ℕ) : ℝ) = (1 : ℕ) := by
    push_cast
    linarith
  have h₂ : 2 * m = 1 := Nat.cast_injective h₁
  omega

/-- Must fail: there is no value for `p = -1`. -/
theorem negative_exponent_not_defined
    (hS : E.GivesMeaning Heads.multipleAngleSum.sym (multipleAngleSumMeaning Real.cos)) (a b z : ℝ) :
    ¬ E.headDefined Heads.multipleAngleSum.sym [a, b, z, -1] := fun h => by
  obtain ⟨m, hm⟩ := (hS _).2.1 h
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- Must fail: there is no value for `p = 1/2`. -/
theorem half_exponent_not_defined
    (hS : E.GivesMeaning Heads.multipleAngleSum.sym (multipleAngleSumMeaning Real.cos)) (a b z : ℝ) :
    ¬ E.headDefined Heads.multipleAngleSum.sym [a, b, z, 1 / 2] := fun h =>
  not_exists_nat_eq_half ((hS _).2.1 h)

/-- Must fail: there is no value for `m = 1/2`. -/
theorem product_half_exponent_not_defined (hS : E.GivesMeaning Heads.multipleAngleProductSum.sym
    (multipleAngleProductSumMeaning Real.cos)) (y z n : ℝ) :
    ¬ E.headDefined Heads.multipleAngleProductSum.sym [y, 1 / 2, z, n] := fun h =>
  not_exists_nat_eq_half ((hS _).2.1 h).1

/-- The parameters `a = b = 0`, `c = 1`, and `n = 2`. -/
noncomputable def parameters : String → ℝ
  | "c" => 1
  | "n" => 2
  | _ => 0

open OSR.Rubi in
/-- `∫ sin(x^2)^2 dx = ∫ (1 - cos(2 x^2))/2 dx` where `sin(x^2) ≠ 0`. -/
theorem square_of_sine (hE : E.Admits HeadSemantics.real [Heads.multipleAngleSum]) {t : ℝ}
    (ht : Real.sin (t ^ 2) ≠ 0) (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ ((1 - Real.cos (2 * t ^ 2)) / 2) t) :
    HasDerivAt Φ (Real.sin (t ^ 2) ^ 2) t := by
  have H := rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected_holds_real.2 E hE
  have value : ∀ v, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update parameters "x" v) rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.body = Real.sin (v ^ 2) ^ 2 := by
    intro v
    simp [rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected, rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated, evalWithPowers, parameters, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real]
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update parameters "x" v) rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.body := by
    have hc : ContinuousAt (fun v : ℝ => Real.sin (v ^ 2)) t := by fun_prop
    filter_upwards [hc.eventually_ne ht] with v hv
    have hv' : 0 < Real.sin (v ^ 2) ∨
        (Real.sin (v ^ 2) ≠ 0 ∧ ∃ k : ℤ, (2 : ℝ) = k) := .inr ⟨hv, 2, by norm_num⟩
    simp [rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected,
      rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers,
      parameters, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real]
    exact ⟨.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), fun h => absurd h (by decide)⟩, hv'⟩
  have hcond : ∀ c ∈ rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) parameters c := by
    intro c hc
    simp only [rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by
        norm_num [evalWithPowers, parameters])⟩
    · exact ⟨trivial, trivial, .inl (by
        change ((0 : ℤ) : ℝ) < 2
        norm_num)⟩
  have h₁ := multiple_angles_read (PowerDerivativeLaws.realWithHeads E) (reads_cosine_real E)
    (fun _ => hE Heads.multipleAngleSum (by simp) _ rfl) (fun h => absurd h (by decide))
    (ρ := Function.update parameters "x" t) (e := rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.body)
    (s := newIntegrand rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected) (ps := ["n"]) rfl
    (fun p hp => ⟨2, by obtain rfl := List.mem_singleton.1 hp; simp [parameters]⟩)
    hd.self_of_nhds
  have h₂ := ((H parameters hcond t hd).2 (fun _ => Φ) (fun i hi => by
    obtain rfl := List.mem_singleton.1 hi
    refine h.congr_deriv ?_
    refine Eq.trans ?_ (h₁.2.trans (value t)).symm
    rw [Real.cos_two_mul, Real.sin_sq]
    ring)).2
  change HasDerivAt Φ (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) (Function.update parameters "x" t)
    rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.body) t at h₂
  exact h₂.congr_deriv (value t)

end OSRTest.MultipleAngleSums
