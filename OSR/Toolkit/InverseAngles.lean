module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReductionDerivative

@[expose] public section

/-!
# Multiples of `arctan(tan u)`, `arccos(cos u)`, and `arcsin(sin u)`

`arctan(tan u)` is `u` plus a multiple of `π`. So the sine and the cosine of an even multiple of it are
those of the same multiple of `u`, and those of an odd multiple have one common sign.  In the same way for
`arccos(cos u) = ± u + 2 k π` and `arcsin(sin u)`, where the square root of `1 - cos(u)²` has the same sign.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Multiples of `arctan(tan u)`.  It has a value where `cos(u)²` is off the cut of the square root. -/
structure TrigOfMultipleArctanTanLaws {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  defined : ∀ u, I.cos u ≠ 0 → P.powDefined (I.cos u ^ 2) 2⁻¹ → I.arctanDefined (I.tan u)
  even : ∀ u, I.cos u ≠ 0 → ∀ j : ℤ, I.sin (2 * j * I.arctan (I.tan u)) = I.sin (2 * j * u) ∧
    I.cos (2 * j * I.arctan (I.tan u)) = I.cos (2 * j * u)
  odd : ∀ u, I.cos u ≠ 0 → ∃ σ : 𝕜, σ ^ 2 = 1 ∧ ∀ j : ℤ,
    I.sin ((2 * j + 1) * I.arctan (I.tan u)) = σ * I.sin ((2 * j + 1) * u) ∧
    I.cos ((2 * j + 1) * I.arctan (I.tan u)) = σ * I.cos ((2 * j + 1) * u)

/-- Multiples of `arccos(cos u)` and `arcsin(sin u)`, where the square root has a value. -/
structure TrigOfMultipleArcsinArccosLaws {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  arccos : ∀ u, I.rootDefined (1 - I.cos u ^ 2) 2 → 1 - I.cos u ^ 2 ≠ 0 → I.fnDefined .arccos (I.cos u) ∧
    ∃ σ : 𝕜, σ ^ 2 = 1 ∧ I.root (1 - I.cos u ^ 2) 2 = σ * I.sin u ∧
      ∀ j : ℤ, I.sin (j * I.fn .arccos (I.cos u)) = σ * I.sin (j * u)
  arcsin : ∀ u, I.rootDefined (1 - I.sin u ^ 2) 2 → 1 - I.sin u ^ 2 ≠ 0 → I.fnDefined .arcsin (I.sin u) ∧
    ∃ σ : 𝕜, σ ^ 2 = 1 ∧ I.root (1 - I.sin u ^ 2) 2 = σ * I.cos u ∧
      ∀ j : ℤ, I.sin (2 * j * I.fn .arcsin (I.sin u)) = σ * I.sin (2 * j * u) ∧
        I.cos ((2 * j + 1) * I.fn .arcsin (I.sin u)) = σ * I.cos ((2 * j + 1) * u)

section real

theorem exists_int_arctan_tan_eq_real (u : ℝ) (h : Real.cos u ≠ 0) : ∃ k : ℤ, Real.arctan (Real.tan u) = u + k * Real.pi := by
  have h1 : Real.tan (Real.arctan (Real.tan u)) = Real.tan u := Real.tan_arctan _
  have h2 : Real.cos (Real.arctan (Real.tan u)) ≠ 0 := (Real.cos_arctan_pos _).ne'
  have h3 : Real.sin (Real.arctan (Real.tan u) - u) = 0 := by
    have h4 := Real.tan_mul_cos h2
    have h5 := Real.tan_mul_cos h
    rw [h1] at h4
    rw [Real.sin_sub]
    linear_combination -Real.cos u * h4 + Real.cos (Real.arctan (Real.tan u)) * h5
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h3
  exact ⟨k, by linear_combination -hk⟩

theorem TrigOfMultipleArctanTanLaws.realWithHeads (E : HeadInterpretation ℝ) : TrigOfMultipleArctanTanLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  defined _ _ _ := trivial
  even u h j := by
    obtain ⟨k, hk⟩ := exists_int_arctan_tan_eq_real u h
    change Real.sin (2 * j * Real.arctan (Real.tan u)) = Real.sin _ ∧ Real.cos (2 * j * Real.arctan (Real.tan u)) = Real.cos _
    rw [hk, show 2 * (j : ℝ) * (u + k * Real.pi) = 2 * j * u + ((j * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact ⟨Real.sin_add_int_mul_two_pi _ _, Real.cos_add_int_mul_two_pi _ _⟩
  odd u h := by
    obtain ⟨k, hk⟩ := exists_int_arctan_tan_eq_real u h
    refine ⟨(-1) ^ k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num, fun j => ?_⟩
    change Real.sin ((2 * j + 1) * Real.arctan (Real.tan u)) = _ * Real.sin _ ∧
      Real.cos ((2 * j + 1) * Real.arctan (Real.tan u)) = _ * Real.cos _
    rw [hk, show (2 * (j : ℝ) + 1) * (u + k * Real.pi) = (2 * j + 1) * u + k * Real.pi +
      ((j * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact ⟨(Real.sin_add_int_mul_two_pi _ _).trans (Real.sin_add_int_mul_pi _ _),
      (Real.cos_add_int_mul_two_pi _ _).trans (Real.cos_add_int_mul_pi _ _)⟩

theorem TrigOfMultipleArcsinArccosLaws.realWithHeads (E : HeadInterpretation ℝ) : TrigOfMultipleArcsinArccosLaws (FieldInterpretation.real.withHeadInterpretation E) where
  arccos u _ _ := by
    refine ⟨⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩, ?_⟩
    change ∃ σ : ℝ, σ ^ 2 = 1 ∧ Real.sqrt (1 - Real.cos u ^ 2) = σ * Real.sin u ∧
      ∀ j : ℤ, Real.sin (j * Real.arccos (Real.cos u)) = σ * Real.sin (j * u)
    have h1 := Real.cos_arccos (Real.neg_one_le_cos u) (Real.cos_le_one u)
    have h2 := Real.sin_arccos (Real.cos u)
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h1.symm
    · refine ⟨1, one_pow 2, ?_, fun j => ?_⟩
      · rw [← h2, hk, show 2 * (k : ℝ) * Real.pi + u = u + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, one_mul]
      · rw [hk, show (j : ℝ) * (2 * k * Real.pi + u) = j * u + ((j * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi, one_mul]
    · refine ⟨-1, by norm_num, ?_, fun j => ?_⟩
      · rw [← h2, hk, show 2 * (k : ℝ) * Real.pi - u = -u + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_one_mul]
      · rw [hk, show (j : ℝ) * (2 * k * Real.pi - u) = -(j * u) + ((j * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_one_mul]
  arcsin u _ _ := by
    refine ⟨⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩, ?_⟩
    change ∃ σ : ℝ, σ ^ 2 = 1 ∧ Real.sqrt (1 - Real.sin u ^ 2) = σ * Real.cos u ∧
      ∀ j : ℤ, Real.sin (2 * j * Real.arcsin (Real.sin u)) = σ * Real.sin (2 * j * u) ∧
        Real.cos ((2 * j + 1) * Real.arcsin (Real.sin u)) = σ * Real.cos ((2 * j + 1) * u)
    have h1 := Real.sin_arcsin (Real.neg_one_le_sin u) (Real.sin_le_one u)
    have h2 := Real.cos_arcsin (Real.sin u)
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h1.symm
    · refine ⟨1, one_pow 2, ?_, fun j => ⟨?_, ?_⟩⟩
      · rw [← h2, hk, show 2 * (k : ℝ) * Real.pi + u = u + k * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, one_mul]
      · rw [hk, show 2 * (j : ℝ) * (2 * k * Real.pi + u) = 2 * j * u + ((2 * j * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi, one_mul]
      · rw [hk, show (2 * (j : ℝ) + 1) * (2 * k * Real.pi + u) = (2 * j + 1) * u +
          (((2 * j + 1) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi, one_mul]
    · refine ⟨-1, by norm_num, ?_, fun j => ⟨?_, ?_⟩⟩
      · rw [← h2, hk, show (2 * (k : ℝ) + 1) * Real.pi - u = Real.pi - u + k * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi_sub, neg_one_mul]
      · rw [hk, show 2 * (j : ℝ) * ((2 * k + 1) * Real.pi - u) = -(2 * j * u) +
          ((j * (2 * k + 1) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi,
          Real.sin_neg, neg_one_mul]
      · rw [hk, show (2 * (j : ℝ) + 1) * ((2 * k + 1) * Real.pi - u) = Real.pi - (2 * j + 1) * u +
          ((2 * j * k + j + k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi,
          Real.cos_pi_sub, neg_one_mul]

end real

section complex

theorem tan_ne_I_and_ne_neg_I (u : ℂ) (h : Complex.cos u ≠ 0) : Complex.tan u ≠ Complex.I ∧ Complex.tan u ≠ -Complex.I := by
  have h1 := Complex.sin_sq_add_cos_sq u
  have h2 : 1 + Complex.tan u ^ 2 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]
    intro h3
    field_simp at h3
    exact one_ne_zero (h1.symm.trans (by linear_combination h3))
  constructor <;> intro h3 <;> rw [h3] at h2 <;> simp at h2

theorem cos_arctan_ne_zero_complex {z : ℂ} (h1 : z ≠ Complex.I) (h2 : z ≠ -Complex.I) : Complex.cos (ComplexFunctions.arctan z) ≠ 0 := by
  intro h
  have h3 := ComplexFunctions.tan_arctan h1 h2
  rw [Complex.tan_eq_sin_div_cos, h, div_zero] at h3
  rw [← h3] at h
  simp [ComplexFunctions.arctan_zero] at h

theorem cos_arcsin_complex (z : ℂ) : Complex.cos (ComplexFunctions.arcsin z) = ComplexFunctions.sqrt (1 - z ^ 2) := by
  have h1 : ComplexFunctions.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := by
    rw [ComplexFunctions.sqrt, ← Complex.cpow_nat_mul]
    norm_num
  have h2 : (Complex.I * z + ComplexFunctions.sqrt (1 - z ^ 2)) * (-(Complex.I * z) + ComplexFunctions.sqrt (1 - z ^ 2)) = 1 := by
    linear_combination h1 - z ^ 2 * Complex.I_sq
  have h3 := left_ne_zero_of_mul_eq_one h2
  have h4 : ComplexFunctions.arcsin z * Complex.I = Complex.log (Complex.I * z + ComplexFunctions.sqrt (1 - z ^ 2)) := by
    rw [ComplexFunctions.arcsin]
    linear_combination -Complex.log (Complex.I * z + ComplexFunctions.sqrt (1 - z ^ 2)) * Complex.I_sq
  rw [Complex.cos, neg_mul, Complex.exp_neg, h4, Complex.exp_log h3, inv_eq_of_mul_eq_one_right h2]
  ring

theorem cos_arccos_complex (z : ℂ) : Complex.cos (ComplexFunctions.arccos z) = z := by
  rw [ComplexFunctions.arccos, Complex.cos_pi_div_two_sub, sin_arcsin]

theorem sin_arccos_complex (z : ℂ) : Complex.sin (ComplexFunctions.arccos z) = ComplexFunctions.sqrt (1 - z ^ 2) := by
  rw [ComplexFunctions.arccos, Complex.sin_pi_div_two_sub, cos_arcsin_complex]

theorem exists_int_arctan_tan_eq_complex (u : ℂ) (h : Complex.cos u ≠ 0) : ∃ k : ℤ, ComplexFunctions.arctan (Complex.tan u) = u + k * (Real.pi : ℂ) := by
  have hu := tan_ne_I_and_ne_neg_I u h
  have h1 := ComplexFunctions.tan_arctan hu.1 hu.2
  have h2 := cos_arctan_ne_zero_complex hu.1 hu.2
  have h3 : Complex.sin (ComplexFunctions.arctan (Complex.tan u) - u) = 0 := by
    have h4 := Complex.tan_mul_cos h2
    have h5 := Complex.tan_mul_cos h
    rw [h1] at h4
    rw [Complex.sin_sub]
    linear_combination -Complex.cos u * h4 + Complex.cos (ComplexFunctions.arctan (Complex.tan u)) * h5
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h3
  exact ⟨k, by linear_combination hk⟩

theorem TrigOfMultipleArctanTanLaws.complexWithHeads (E : HeadInterpretation ℂ) : TrigOfMultipleArctanTanLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  defined u h hp := by
    replace h : Complex.cos u ≠ 0 := h
    have h1 : 1 + Complex.tan u ^ 2 = (Complex.cos u ^ 2)⁻¹ := by
      rw [Complex.tan_eq_sin_div_cos]
      field_simp
      exact Complex.cos_sq_add_sin_sq u
    change 1 + Complex.tan u ^ 2 ∈ Complex.slitPlane
    rw [h1]
    rcases hp with hp | ⟨-, k, hk⟩
    · exact inv_mem_slitPlane hp
    · have h2 : (2 * k : ℤ) = 1 := by
        have : (2 * k : ℂ) = 1 := by rw [← hk]; norm_num
        exact_mod_cast this
      omega
  even u h j := by
    obtain ⟨k, hk⟩ := exists_int_arctan_tan_eq_complex u h
    change Complex.sin (2 * j * ComplexFunctions.arctan (Complex.tan u)) = Complex.sin _ ∧ Complex.cos (2 * j * ComplexFunctions.arctan (Complex.tan u)) = Complex.cos _
    rw [hk, show 2 * (j : ℂ) * (u + k * (Real.pi : ℂ)) = 2 * j * u + ((j * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring]
    exact ⟨Complex.sin_add_int_mul_two_pi _ _, Complex.cos_add_int_mul_two_pi _ _⟩
  odd u h := by
    obtain ⟨k, hk⟩ := exists_int_arctan_tan_eq_complex u h
    refine ⟨(-1) ^ k, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num, fun j => ?_⟩
    change Complex.sin ((2 * j + 1) * ComplexFunctions.arctan (Complex.tan u)) = _ * Complex.sin _ ∧
      Complex.cos ((2 * j + 1) * ComplexFunctions.arctan (Complex.tan u)) = _ * Complex.cos _
    rw [hk, show (2 * (j : ℂ) + 1) * (u + k * (Real.pi : ℂ)) = (2 * j + 1) * u + k * (Real.pi : ℂ) +
      ((j * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring]
    exact ⟨(Complex.sin_add_int_mul_two_pi _ _).trans (by rw [Complex.sin_antiperiodic.add_int_mul_eq, Int.cast_negOnePow]),
      (Complex.cos_add_int_mul_two_pi _ _).trans (by rw [Complex.cos_antiperiodic.add_int_mul_eq, Int.cast_negOnePow])⟩

theorem TrigOfMultipleArcsinArccosLaws.complexWithHeads (E : HeadInterpretation ℂ) : TrigOfMultipleArcsinArccosLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  arccos u hr h0 := by
    refine ⟨hr.2.resolve_right h0, ?_⟩
    change ∃ σ : ℂ, σ ^ 2 = 1 ∧ ComplexFunctions.sqrt (1 - Complex.cos u ^ 2) = σ * Complex.sin u ∧
      ∀ j : ℤ, Complex.sin (j * ComplexFunctions.arccos (Complex.cos u)) = σ * Complex.sin (j * u)
    have h1 := cos_arccos_complex (Complex.cos u)
    have h2 := sin_arccos_complex (Complex.cos u)
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 h1.symm
    · refine ⟨1, one_pow 2, ?_, fun j => ?_⟩
      · rw [← h2, hk, show 2 * (k : ℂ) * (Real.pi : ℂ) + u = u + k * (2 * (Real.pi : ℂ)) by ring,
          Complex.sin_add_int_mul_two_pi, one_mul]
      · rw [hk, show (j : ℂ) * (2 * k * (Real.pi : ℂ) + u) = j * u + ((j * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by
          push_cast; ring, Complex.sin_add_int_mul_two_pi, one_mul]
    · refine ⟨-1, by norm_num, ?_, fun j => ?_⟩
      · rw [← h2, hk, show 2 * (k : ℂ) * (Real.pi : ℂ) - u = -u + k * (2 * (Real.pi : ℂ)) by ring,
          Complex.sin_add_int_mul_two_pi, Complex.sin_neg, neg_one_mul]
      · rw [hk, show (j : ℂ) * (2 * k * (Real.pi : ℂ) - u) = -(j * u) + ((j * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by
          push_cast; ring, Complex.sin_add_int_mul_two_pi, Complex.sin_neg, neg_one_mul]
  arcsin u hr h0 := by
    refine ⟨hr.2.resolve_right h0, ?_⟩
    change ∃ σ : ℂ, σ ^ 2 = 1 ∧ ComplexFunctions.sqrt (1 - Complex.sin u ^ 2) = σ * Complex.cos u ∧
      ∀ j : ℤ, Complex.sin (2 * j * ComplexFunctions.arcsin (Complex.sin u)) = σ * Complex.sin (2 * j * u) ∧
        Complex.cos ((2 * j + 1) * ComplexFunctions.arcsin (Complex.sin u)) = σ * Complex.cos ((2 * j + 1) * u)
    have h1 := sin_arcsin (Complex.sin u)
    have h2 := cos_arcsin_complex (Complex.sin u)
    obtain ⟨k, hk | hk⟩ := Complex.sin_eq_sin_iff.1 h1.symm
    · refine ⟨1, one_pow 2, ?_, fun j => ⟨?_, ?_⟩⟩
      · rw [← h2, hk, show 2 * (k : ℂ) * (Real.pi : ℂ) + u = u + k * (2 * (Real.pi : ℂ)) by ring,
          Complex.cos_add_int_mul_two_pi, one_mul]
      · rw [hk, show 2 * (j : ℂ) * (2 * k * (Real.pi : ℂ) + u) = 2 * j * u + ((2 * j * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by
          push_cast; ring, Complex.sin_add_int_mul_two_pi, one_mul]
      · rw [hk, show (2 * (j : ℂ) + 1) * (2 * k * (Real.pi : ℂ) + u) = (2 * j + 1) * u +
          (((2 * j + 1) * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring, Complex.cos_add_int_mul_two_pi, one_mul]
    · refine ⟨-1, by norm_num, ?_, fun j => ⟨?_, ?_⟩⟩
      · rw [← h2, hk, show (2 * (k : ℂ) + 1) * (Real.pi : ℂ) - u = (Real.pi : ℂ) - u + k * (2 * (Real.pi : ℂ)) by ring,
          Complex.cos_add_int_mul_two_pi, Complex.cos_pi_sub, neg_one_mul]
      · rw [hk, show 2 * (j : ℂ) * ((2 * k + 1) * (Real.pi : ℂ) - u) = -(2 * j * u) +
          ((j * (2 * k + 1) : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring, Complex.sin_add_int_mul_two_pi,
          Complex.sin_neg, neg_one_mul]
      · rw [hk, show (2 * (j : ℂ) + 1) * ((2 * k + 1) * (Real.pi : ℂ) - u) = (Real.pi : ℂ) - (2 * j + 1) * u +
          ((2 * j * k + j + k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) by push_cast; ring, Complex.cos_add_int_mul_two_pi,
          Complex.cos_pi_sub, neg_one_mul]

end complex

theorem TrigOfMultipleArcsinArccosLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : TrigOfMultipleArcsinArccosLaws (complexAwayFromLogCut E) :=
  let A := complexWithHeads E
  ⟨A.arccos, A.arcsin⟩

/-- A substitution by the tangent or cotangent of `u`, with the facts on `arctan(tan u)`, that leaves out
the zeros of `p`.  Over ℂ it also leaves out the points where `cos(u)²` is a real number of at most 0:
there `arctan(tan u)` has no value. -/
theorem holdsOffAllCutsWithHeads_of_tangent_substitution {hs : List HeadSemantics} {r : CalculusRule} {p u : Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.excluded = [p] ∧
      r.offCutComplex = [.pow (.app1 .cos u) (.int 2)])
    (hp : ∀ (E : HeadInterpretation ℝ) (env : String → ℝ), exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env p ≠ 0 →
      exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.app1 .cos u) ≠ 0)
    (h : ∀ {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}, InterpretationLaws I P → NonzeroDerivativeMapsAreOpen 𝕜 →
      TrigOfMultipleArctanTanLaws I P → ∀ {F' : Expr}, RestrictedIntegrandHasValueAndPowers I P r.conditions r.body F'
        [(p, .int 0), (.pow (.app1 .cos u) (.int 2), .pow (.int 2) (.int (-1)))] →
      ExcludedPointsAreIsolatedForAllExponents I P "x" r.conditions r.body [p] ∧
        SubstitutionHoldsForAllExponents I P "x" r.conditions F' r.result r.integrals r.substs) :
    (AllHeadsHaveMeaning HeadSemantics.real hs → r.offCutReal = [] → CalculusRule.HoldsOffAllCutsWithHeads hs r .real) ∧
      (AllHeadsHaveMeaning HeadSemantics.complex hs → (∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.offCutComplex) → CalculusRule.HoldsOffAllCutsWithHeads hs r .complex) := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨fun hsup h5 => ⟨hsup, fun E _ => ?_⟩, fun hsup h5 => ⟨hsup, fun E _ => ?_⟩⟩
  · rw [h5]
    simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, h1, h2, h3]
    refine h (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (.realWithHeads E) (restrictedIntegrandHasValueAndPowers_real E _ _ _ _ fun env _ x _ hz z hm => ?_)
    have h6 := hz p (List.mem_singleton_self p)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inr ⟨h6, 0, by simp [exprValue]⟩
    · have h7 := hp E _ h6
      exact .inl (by simp only [exprValue] at h7 ⊢; positivity)
  · have h6 := h5 E
    rw [h4] at h6 ⊢
    have h7 := h (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E r.conditions r.body [.pow (.app1 .cos u) (.int 2)] [p] _ (by simp))
    refine ⟨by rw [h2]; exact h6, ?_⟩
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h3]
    exact ⟨fun env hc t hF e he => h7.1 env hc t
      (hF.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1) e he, h7.2⟩

end OSR.Toolkit
