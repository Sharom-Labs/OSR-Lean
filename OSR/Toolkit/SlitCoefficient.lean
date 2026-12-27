module

public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.HalfPowerLaws
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairs
import OSR.Toolkit.SlitRoots

@[expose] public section

/-! # Square roots of a coefficient that need not be positive

A result with `√b`, `√(2 b)`, or `√(π/b)` has a value over ℂ for every `b` that is not a negative real
number.  `RadicandDerivativeLaws` has what the proofs need of such a `b`: the square root splits off a positive
factor, and `1/b` is again a radicand.  `RadicandDerivativeLaws.erf_pair` is `HalfPowerDerivativeLaws.erf_pair` for these `b`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The laws of the square root of a number other than 0 that has one. -/
structure RadicandDerivativeLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  roots : EllipticRadicandLaws I P
  pos : PositivityLaws I
  inv : ∀ u, SquareRootDefinedAndNonzero I u → SquareRootDefinedAndNonzero I u⁻¹

namespace RadicandDerivativeLaws

theorem real (E : HeadInterpretation ℝ) : RadicandDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  roots := .real E
  pos := .real E
  inv u h := (EllipticRadicandLaws.real E).pos _ (by
    have h1 : 0 ≤ u := h.1.2
    exact inv_pos.2 (lt_of_le_of_ne h1 (Ne.symm h.2)))

theorem complex (E : HeadInterpretation ℂ) : RadicandDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  roots := .complex E
  pos := .complex E
  inv u h := ((BranchCutPointLaws.complex E).inv u h).1

variable {b : 𝕜}

/-- The condition that `√b` is not 0, for `b ≠ 0`. -/
theorem rootDefined_and_root_ne_zero (S : RadicandDerivativeLaws I P) (h : SquareRootDefinedAndNonzero I b) : I.rootDefined b 2 ∧ I.root b 2 ≠ 0 :=
  ⟨h.1, h.ne S.roots⟩

theorem mul (S : RadicandDerivativeLaws I P) {c : 𝕜} (hc : I.lt 0 c) (h : SquareRootDefinedAndNonzero I b) :
    SquareRootDefinedAndNonzero I (c * b) ∧ I.root (c * b) 2 = I.root c 2 * I.root b 2 := SquareRootDefinedAndNonzero.mul S.roots S.pos hc h

theorem squareRootDefinedAndNonzero_mul_of_pos (S : RadicandDerivativeLaws I P) {c : 𝕜} (hc : I.lt 0 c) (h : SquareRootDefinedAndNonzero I b) :
    SquareRootDefinedAndNonzero I (b * c) := mul_comm c b ▸ (S.mul hc h).1

theorem powDefined_of_squareRootDefinedAndNonzero (S : RadicandDerivativeLaws I P) (h : SquareRootDefinedAndNonzero I b) (p : 𝕜) : P.powDefined b p :=
  S.roots.defined _ _ h.1 h.2

theorem erf_constant_factor_eq_inv_root (S : RadicandDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hb : SquareRootDefinedAndNonzero I b) :
    I.root (I.pi * 2⁻¹) 2 * (2 * (I.root I.pi 2)⁻¹ * (I.root (2 * b) 2)⁻¹) = (I.root b 2)⁻¹ := by
  have h1 : I.lt 0 1 := by have := (C.sign.lt_int 0 1).2 (by norm_num); simpa using this
  have h := C.erf_constant_factor_eq_inv_root h1
  have r2 := (C.root_pos _ C.two_pos).2
  have r1 : I.root 1 2 = 1 := by
    have := C.root_mul 2 1 C.two_pos h1
    rw [mul_one] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right r2
  rw [mul_one, r1, inv_one] at h
  rw [(S.mul C.two_pos hb).2, mul_inv]
  linear_combination (I.root b 2)⁻¹ * h

variable {GE GEi R : 𝕜 → 𝕜} {R' a x t : 𝕜}

/-- The `Erf` and `Erfi` terms, for `R = √(a + b x)`, where `b` need not be positive. -/
theorem hasDerivAt_erfi_and_erf_of_linear_root (S : RadicandDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P) (hE : ErfHeadHasItsMeaning I GE) (hEi : ErfiHeadHasItsMeaning I GEi)
    (hb : SquareRootDefinedAndNonzero I b) (hR : HasDerivAt R R' t) (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GEi (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) + I.fn .sinh (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GE (R v * (I.root (2 * b) 2)⁻¹))
      ((I.root b 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) - I.fn .sinh (x * 2⁻¹))) t := by
  have h2 := HalfAnglePairLaws.two_ne_zero_of_laws C
  have hb0 := hb.2
  have hz : (R t * (I.root (2 * b) 2)⁻¹) ^ 2 = a * (b⁻¹ * 2⁻¹) + x * 2⁻¹ := by
    rw [mul_pow, inv_pow, hs, C.inv.root_sq _ (S.mul C.two_pos hb).1.1,
      mul_inv, mul_comm 2⁻¹, linear_mul_inv_two_mul_eq_add_half hb0]
  have d1 := (hEi.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  have d2 := (hE.comp (hR.mul_const (I.root (2 * b) 2)⁻¹)).const_mul (I.root (I.pi * 2⁻¹) 2 *
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))))
  rw [hz, C.fn.exp_add] at d1 d2
  have e1 := C.fn.exp_ne (a * (b⁻¹ * 2⁻¹))
  have e2 := C.fn.exp_ne (x * 2⁻¹)
  have hk := S.erf_constant_factor_eq_inv_root C hb
  simp only [C.fn.cosh_exp, C.fn.sinh_exp] at d1 d2 ⊢
  generalize I.exp (a * (b⁻¹ * 2⁻¹)) = A at *
  generalize I.exp (x * 2⁻¹) = X at *
  constructor
  · refine d1.congr_deriv ?_
    rw [← hk]; field_simp; ring
  · refine d2.congr_deriv ?_
    rw [← hk]; field_simp; ring

end RadicandDerivativeLaws

end OSR.Toolkit
