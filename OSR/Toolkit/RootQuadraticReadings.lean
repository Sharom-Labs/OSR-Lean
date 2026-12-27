module

public import OSR.HeadSemantics
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PiecewiseLinearRoots

/-!
# Reading rules with cube roots and fourth roots of a quadratic binomial

What the powers, inverse tangents and comparisons of these rules are over ℝ and over ℂ, and where `1 + b x²` stays near `x = 0`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The exponent `-1` is an integer; an integer power with it only needs its condition. -/
theorem exists_int_eq_neg_one_iff {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {p : Prop} : (∃ n : ℤ, (-1 : 𝕜) = n ∧ (n < 0 → p)) ↔ p :=
  ⟨fun ⟨n, h, hp⟩ => hp (by have : n = -1 := by exact_mod_cast h.symm
                            omega), fun h => ⟨-1, by simp, fun _ => h⟩⟩

/-- The exponent `-1` is an integer. -/
theorem exists_int_eq_neg_one_and_true_iff {𝕜 : Type} [Field 𝕜] : (∃ n : ℤ, (-1 : 𝕜) = n ∧ True) ↔ True := iff_true_intro ⟨-1, by simp, trivial⟩

/-- The exponent `2` is an integer that is not negative. -/
theorem exists_int_eq_two_iff {𝕜 : Type} [Field 𝕜] {p : Prop} : (∃ n : ℤ, (2 : 𝕜) = n ∧ (n < 0 → p)) ↔ True :=
  iff_true_intro ⟨2, by norm_num, by omega⟩

/-- What powers and `<` are over ℝ in the rules with cube roots and fourth roots. -/
theorem root_quadratic_readings_real :
    (∀ u p : ℝ, PowerExtension.real.pow u p = u ^ p) ∧
      (∀ u : ℝ, PowerExtension.real.powDefined u (-1) ↔ ¬u = 0) ∧
      (∀ u : ℝ, FieldInterpretation.real.toInt? u = intValue? u) ∧
      (∀ u w : ℝ, FieldInterpretation.real.lt u w ↔ u < w) ∧
      (∀ u : ℝ, PowerExtension.real.powDefined u 3⁻¹ ↔ 0 < u) ∧
      (∀ u : ℝ, PowerExtension.real.powDefined u 4⁻¹ ↔ 0 < u) :=
  ⟨fun _ _ => rfl, fun u => ⟨fun h => h.elim (·.ne') (·.1), fun h => .inr ⟨h, -1, by simp⟩⟩, fun _ => rfl, fun _ _ => .rfl,
    fun u => (real_with_heads_pow_defined_thirds .none u).2.2, fun u => (real_with_heads_pow_defined_quarters .none u).2.2⟩

/-- Near 0 the radicand `1 + b x²` is positive and the other factor is not 0. -/
theorem eventually_quadratic_pos_and_ne_zero (b : ℝ) {c : ℝ} (hc : c ≠ 0) : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + b * v ^ 2 ∧ c + v ^ 2 ≠ 0 := by
  have h1 : ContinuousAt (fun v : ℝ => 1 + b * v ^ 2) 0 := by fun_prop
  have h2 : ContinuousAt (fun v : ℝ => c + v ^ 2) 0 := by fun_prop
  exact (h1.eventually (lt_mem_nhds (by simp))).and (h2.eventually_ne (by simpa using hc))

/-- Near 0 the radicand `1 + b x²` is off the cut and the other factor is not 0. -/
theorem eventually_quadratic_mem_slitPlane_and_ne_zero (b : ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 1 + b * v ^ 2 ∈ Complex.slitPlane ∧ c + v ^ 2 ≠ 0 := by
  have h1 : ContinuousAt (fun v : ℂ => 1 + b * v ^ 2) 0 := by fun_prop
  have h2 : ContinuousAt (fun v : ℂ => c + v ^ 2) 0 := by fun_prop
  exact (h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))).and (h2.eventually_ne (by simpa using hc))

/-- What the functions and powers of the cube-root rules of section 1.1.2.3 are over ℂ. -/
theorem root_quadratic_readings_complex (E : HeadInterpretation ℂ) :
    (∀ u p : ℂ, (PowerExtension.complexWithHeads E).pow u p = u ^ p) ∧
      (∀ u : ℂ, (PowerExtension.complexWithHeads E).powDefined u (-1) ↔ ¬u = 0) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).toInt? u = intValue? u) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).root u 2 = ComplexFunctions.sqrt u) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2 ↔ u ∈ Complex.slitPlane ∨ u = 0) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).arctan u = ComplexFunctions.arctan u) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane) ∧
      (∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh u = ComplexFunctions.arctanh u) ∧
      (∀ u : ℂ, 1 + -1 * u ^ 2 ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh u) ∧
      (∀ u w : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lt u w ↔ u.im = 0 ∧ w.im = 0 ∧ u.re < w.re) :=
  ⟨fun _ _ => rfl, fun u => ⟨fun h => h.elim Complex.slitPlane_ne_zero (·.1), fun h => .inr ⟨h, -1, by simp⟩⟩, fun _ => rfl, fun _ => rfl,
    fun _ => and_iff_right intValue_complex_two, fun _ => rfl, fun _ => .rfl, fun _ => rfl,
    fun _ h => (arctanh_defined_and_hasDerivAt_complex E h).1, fun _ _ => .rfl⟩

theorem two_mem_slitPlane : (2 : ℂ) ∈ Complex.slitPlane := .inl (by norm_num)

theorem three_mem_slitPlane : (3 : ℂ) ∈ Complex.slitPlane := .inl (by norm_num)

/-- `1/4` is not an integer. -/
theorem inv_four_int_or_iff {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (4⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p := by
  refine or_iff_right fun ⟨n, h, _⟩ => ?_
  have h4 : (4 : 𝕜) ≠ 0 := by norm_num
  have h1 : (4 * n : 𝕜) = 1 := by rw [← h, mul_inv_cancel₀ h4]
  have : 4 * n = 1 := by exact_mod_cast h1
  omega

/-- The exponent `3` is an integer that is not negative. -/
theorem exists_int_eq_three_iff {𝕜 : Type} [Field 𝕜] {p : Prop} : (∃ n : ℤ, (3 : 𝕜) = n ∧ (n < 0 → p)) ↔ True :=
  iff_true_intro ⟨3, by norm_num, by omega⟩

/-- A fourth root over ℂ is defined exactly off the cut. -/
theorem complexWithHeads_powDefined_fourth_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (4⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (4⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((inv_four_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

end OSR.Toolkit
