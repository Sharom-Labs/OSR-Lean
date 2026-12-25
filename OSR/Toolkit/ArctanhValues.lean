module

public import OSR.Toolkit.InverseTangentHalfPowers
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section

/-! # The hyperbolic sine and cosine of an inverse hyperbolic tangent

`cosh (arctanh u) = 1/√(1 - u²)` and `sinh (arctanh u) = u/√(1 - u²)`, over ℝ and over ℂ, wherever `arctanh u` has a value. With
them the substitution `y = arctanh(c x)` turns `d - c² d x²` into a power of `cosh y`. There `1 - u²` is off the branch cut of the
square root, so no point has to be left out. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `k = u (k u⁻¹)`. -/
theorem eq_mul_mul_inv {K : Type} [Field K] {u k : K} (h : u ≠ 0) : k = u * (k * u⁻¹) := by field_simp

/-- The values of the hyperbolic functions at an inverse hyperbolic tangent. -/
structure ArctanhValues {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  ne : ∀ u, I.fnDefined .arctanh u → 1 + -u ^ 2 ≠ 0
  arctanh : ∀ u, I.fnDefined .arctanh u → HasDerivAt (I.fn .arctanh) (1 + -u ^ 2)⁻¹ u
  root : ∀ u, I.fnDefined .arctanh u → I.rootDefined (1 + -u ^ 2) 2
  cosh : ∀ u, I.fnDefined .arctanh u → I.fn .cosh (I.fn .arctanh u) = (I.root (1 + -u ^ 2) 2)⁻¹
  sinh : ∀ u, I.fnDefined .arctanh u → I.fn .sinh (I.fn .arctanh u) = u * (I.root (1 + -u ^ 2) 2)⁻¹

theorem ArctanhValues.of {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P)
    (V : InverseFunctionDerivativeLaws I) : ArctanhValues I := by
  have L := F.toInterpretationLaws
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have key : ∀ u, I.fnDefined .arctanh u → ∃ a b : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 = 1 + u ∧ b ^ 2 = 1 + -u ∧
      I.root (1 + -u ^ 2) 2 = a * b ∧ I.exp (I.fn .arctanh u) = a * b⁻¹ := fun u h => by
    obtain ⟨C, X⟩ := conjugatePowers_arctanh F J h
    have hh : (2 : 𝕜)⁻¹ + 2⁻¹ = 1 := by norm_num
    have p1 : ∀ z, P.pow z 1 = z := fun z => by simpa using L.pow.pow_int z 1
    have x1 := X 1
    rw [one_mul, one_mul] at x1
    refine ⟨P.pow (1 + u) 2⁻¹, P.pow (1 + -u) 2⁻¹, L.pow_ne (C.left _), L.pow_ne (C.right _), ?_, ?_, ?_, x1⟩
    · rw [sq, ← (L.alg.add _ _ _ (C.left 2⁻¹) (C.left 2⁻¹)).2, hh, p1]
    · rw [sq, ← (L.alg.add _ _ _ (C.right 2⁻¹) (C.right 2⁻¹)).2, hh, p1]
    · rw [← (C.prod _).2, L.pow_half _ (L.pow.ne_zero _ _ (C.prod 1).1)]
  have hne : ∀ u, I.fnDefined .arctanh u → 1 + -u ^ 2 ≠ 0 := fun u h => by
    have := V.arctanh_ne u h
    rwa [sub_eq_add_neg] at this
  refine ⟨hne, fun u h => ?_, fun u h => ((conjugatePowers_arctanh F J h).1.root_defined L).1, fun u h => ?_, fun u h => ?_⟩
  · simpa only [sub_eq_add_neg] using V.arctanh u h
  · obtain ⟨a, b, a0, b0, ha, hb, hr, he⟩ := key u h
    rw [L.fn.cosh_exp, he, hr]
    field_simp
    linear_combination ha + hb
  · obtain ⟨a, b, a0, b0, ha, hb, hr, he⟩ := key u h
    rw [L.fn.sinh_exp, he, hr]
    field_simp
    linear_combination ha - hb

theorem ArctanhValues.realWithHeads (E : HeadInterpretation ℝ) : ArctanhValues (FieldInterpretation.real.withHeadInterpretation E) :=
  .of (.realWithHeads E) (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)

theorem ArctanhValues.complexWithHeads (E : HeadInterpretation ℂ) : ArctanhValues (FieldInterpretation.complex.withHeadInterpretation E) :=
  .of (.complexWithHeads E) (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)

theorem InverseRootPowerLaw.complexWithHeads (E : HeadInterpretation ℂ) : InverseRootPowerLaw (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) :=
  fun z q hz => complex_away_from_log_cut E z q hz

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `x √((c² x² - 1)/(c² x²)) / √(d + e x²)` is locally constant for `e = -c² d`. -/
theorem InterpretationLaws.hasDerivAt_mul_sqrt_reciprocal_ratio_zero (L : InterpretationLaws I P) {c d e t : 𝕜} (c0 : c ≠ 0) (t0 : t ≠ 0)
    (h1 : SquareRootDefinedAndNonzero I ((c ^ 2 * t ^ 2 + -1 * 1) * (c ^ 2 * t ^ 2)⁻¹)) (h2 : SquareRootDefinedAndNonzero I (d + e * t ^ 2)) (he : e = -(c ^ 2 * d)) :
    HasDerivAt (fun v => v * I.root ((c ^ 2 * v ^ 2 + -1 * 1) * (c ^ 2 * v ^ 2)⁻¹) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) 0 t := by
  have n0 : c ^ 2 * t ^ 2 + -1 * 1 ≠ 0 := left_ne_zero_of_mul h1.2
  have hs : HasDerivAt (fun v => c ^ 2 * v ^ 2) (c ^ 2 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (c ^ 2)
  have s1 : HasLogarithmicDerivativeAt (fun v => c ^ 2 * v ^ 2 + -1 * 1) (c ^ 2 * (2 * t) * (c ^ 2 * t ^ 2 + -1 * 1)⁻¹) t :=
    ⟨n0, (hs.add_const _).congr_deriv (eq_mul_mul_inv n0)⟩
  have s2 : HasLogarithmicDerivativeAt (fun v => c ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0), hs.congr_deriv (by field_simp)⟩
  have s3 : HasLogarithmicDerivativeAt (fun v => d + e * v ^ 2) (c ^ 2 * (2 * t) * (c ^ 2 * t ^ 2 + -1 * 1)⁻¹) t := by
    refine ⟨h2.2, (((hasDerivAt_pow 2 t).const_mul e).const_add d).congr_deriv ?_⟩
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [he, show d + -(c ^ 2 * d) * t ^ 2 = -d * (c ^ 2 * t ^ 2 + -1 * 1) by ring]
    linear_combination (d * (c ^ 2 * (2 * t))) * mul_inv_cancel₀ n0
  exact (((hasLogarithmicDerivativeAt_id t0).mul ((s1.mul s2.inv).root L h1.1)).mul (s3.root L h2.1).inv).hasDerivAt_zero (by
    field_simp
    ring)

/-- `√(1 - c² x²)/√(d + e x²)` is locally constant for `e = -c² d`. -/
theorem InterpretationLaws.hasDerivAt_sqrt_one_sub_div_sqrt_zero (L : InterpretationLaws I P) {c d e t : 𝕜} (h1 : SquareRootDefinedAndNonzero I (1 + -1 * c ^ 2 * t ^ 2)) (h2 : SquareRootDefinedAndNonzero I (d + e * t ^ 2))
    (he : e = -(c ^ 2 * d)) :
    HasDerivAt (fun v => I.root (1 + -1 * c ^ 2 * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) 0 t := by
  have n0 := h1.2
  have hs : HasDerivAt (fun v => -1 * c ^ 2 * v ^ 2) (-1 * c ^ 2 * (2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).congr_deriv (by push_cast; ring)
  have s1 : HasLogarithmicDerivativeAt (fun v => 1 + -1 * c ^ 2 * v ^ 2) (-1 * c ^ 2 * (2 * t) * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t :=
    ⟨n0, (hs.const_add 1).congr_deriv (eq_mul_mul_inv n0)⟩
  have s3 : HasLogarithmicDerivativeAt (fun v => d + e * v ^ 2) (-1 * c ^ 2 * (2 * t) * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t := by
    have e1 : d + e * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) := by rw [he]; ring
    have d0 : d ≠ 0 := left_ne_zero_of_mul (e1 ▸ h2.2)
    refine ⟨h2.2, (((hasDerivAt_pow 2 t).const_mul e).const_add d).congr_deriv ?_⟩
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [e1, he]
    linear_combination (d * (c ^ 2 * (2 * t))) * mul_inv_cancel₀ n0
  exact ((s1.root L h1.1).mul (s3.root L h2.1).inv).hasDerivAt_zero (by ring)
end

end OSR.Toolkit
