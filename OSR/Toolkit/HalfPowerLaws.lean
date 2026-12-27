module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.SignCalc
import Mathlib.Analysis.Complex.CauchyIntegral
import OSR.FractionalPower.ComplexArccosh
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.SlitPlaneFromDefined
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.ThreeHalves
import OSR.Toolkit.UniqueSquareRoots

@[expose] public section

/-! # The laws of the functions and square roots that half angles use, over the reals and the complex numbers. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The laws of the functions, inverse functions, and square roots these integrals use. -/
structure HalfPowerDerivativeLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  fn : TrigAndExpLaws I
  pos : PositivityLaws I
  sign : SignSymmetryLaws I
  inv : InverseFunctionDerivativeLaws I
  val : InverseFunctionValueLaws I
  ch : ArccoshDerivativeLaws I
  chv : ArccoshValueLaws I
  /-- A radicand with a nonzero derivative is not zero where its root is defined all around. -/
  radicand_ne : ∀ (f f' : 𝕜 → 𝕜) (t : 𝕜), (∀ᶠ v in 𝓝 t, HasDerivAt f (f' v) v) →
    (∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2) → f' t ≠ 0 → f t ≠ 0
  neg_one : ¬ I.fnDefined .arccosh (-1)
  pi_pos : I.lt 0 I.pi
  lt_ne : ∀ c, I.lt 0 c → c ≠ 0
  root_pos : ∀ c, I.lt 0 c → I.rootDefined c 2 ∧ I.root c 2 ≠ 0
  root_mul : ∀ c u, I.lt 0 c → I.lt 0 u → I.root (c * u) 2 = I.root c 2 * I.root u 2
  not_int : ∀ n : ℤ, (3 * 2⁻¹ : 𝕜) ≠ n
  three_half : ∀ u, P.powDefined u (3 * 2⁻¹) →
    I.rootDefined u 2 ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2
  three_half_pos : ∀ c, I.lt 0 c → P.powDefined c (3 * 2⁻¹)
  arccosh_half : ∀ u, I.fnDefined .arccosh u →
    I.root (-1 + u) 2 = I.root 2 2 * I.fn .sinh (I.fn .arccosh u * 2⁻¹) ∧
      I.root (1 + u) 2 = I.root 2 2 * I.fn .cosh (I.fn .arccosh u * 2⁻¹)
  arccos_half : ∀ u, I.fnDefined .arccos u →
    I.rootDefined (1 - u) 2 ∧ I.rootDefined (1 + u) 2 ∧
    I.root (1 - u) 2 = I.root 2 2 * I.sin (I.fn .arccos u * 2⁻¹) ∧
      I.root (1 + u) 2 = I.root 2 2 * I.cos (I.fn .arccos u * 2⁻¹)

theorem HalfPowerDerivativeLaws.real (E : HeadInterpretation ℝ) :
    HalfPowerDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  fn := TrigAndExpLaws.realWithHeads E
  pos := PositivityLaws.real E
  sign := SignSymmetryLaws.real E
  inv := ⟨InverseFunctionDerivativeLaws.real.root_sq, InverseFunctionDerivativeLaws.real.root, InverseFunctionDerivativeLaws.real.root_nhds, InverseFunctionDerivativeLaws.real.arctanh_ne,
    InverseFunctionDerivativeLaws.real.arctanh, InverseFunctionDerivativeLaws.real.arctanh_nhds, InverseFunctionDerivativeLaws.real.arcsinh_root,
    InverseFunctionDerivativeLaws.real.arcsinh, InverseFunctionDerivativeLaws.real.arcsinh_nhds, InverseFunctionDerivativeLaws.real.arccos_iff,
    InverseFunctionDerivativeLaws.real.arcsin_root, InverseFunctionDerivativeLaws.real.arcsin, InverseFunctionDerivativeLaws.real.arccos, InverseFunctionDerivativeLaws.real.arcsin_nhds,
    InverseFunctionDerivativeLaws.real.arcsin_ne⟩
  val := ⟨InverseFunctionValueLaws.real.sin_arcsin, InverseFunctionValueLaws.real.cos_arcsin, InverseFunctionValueLaws.real.cos_arccos,
    InverseFunctionValueLaws.real.sin_arccos, InverseFunctionValueLaws.real.sinh_arcsinh, InverseFunctionValueLaws.real.cosh_arcsinh,
    InverseFunctionValueLaws.real.arctanh_ln⟩
  ch := ⟨ArccoshDerivativeLaws.real.zero, ArccoshDerivativeLaws.real.root, ArccoshDerivativeLaws.real.arccosh, ArccoshDerivativeLaws.real.nhds,
    ArccoshDerivativeLaws.real.ne⟩
  chv := ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩
  radicand_ne f f' t hf h h0 e := by
    have h2 : IsLocalMin f t := h.mono fun v hv => e ▸ (hv.2 : 0 ≤ f v)
    exact h0 (h2.hasDerivAt_eq_zero hf.self_of_nhds)
  neg_one h := by
    have h : (1 : ℝ) ≤ -1 := h
    norm_num at h
  pi_pos := Real.pi_pos
  lt_ne _ h := ne_of_gt h
  root_pos := (SquareRootLaws.real E).pos
  root_mul c u h _ := Real.sqrt_mul (le_of_lt h) u
  not_int := three_half_ne_int
  three_half u h := by
    have h : 0 < u := h.resolve_right fun h => h.2.elim three_half_ne_int
    refine ⟨((SquareRootLaws.real E).pos u h).1, ?_⟩
    change u ^ (3 * 2⁻¹ : ℝ) = u * √u
    rw [Real.sqrt_eq_rpow, show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one]
  three_half_pos _ h := .inl h
  arccosh_half u h := by
    have h : 1 ≤ u := h
    have h0 : 0 ≤ Real.arcosh u * 2⁻¹ := by have := Real.arcosh_nonneg h; positivity
    have h1 := Real.cosh_arcosh h
    have h2 := Real.cosh_two_mul (Real.arcosh u * 2⁻¹)
    have h3 := Real.cosh_sq (Real.arcosh u * 2⁻¹)
    rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, h1] at h2
    change √(-1 + u) = √2 * Real.sinh _ ∧ √(1 + u) = √2 * Real.cosh _
    rw [show -1 + u = 2 * Real.sinh (Real.arcosh u * 2⁻¹) ^ 2 by linarith,
      show 1 + u = 2 * Real.cosh (Real.arcosh u * 2⁻¹) ^ 2 by linarith,
      Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le,
      Real.sqrt_sq (Real.sinh_nonneg_iff.2 h0), Real.sqrt_sq (Real.cosh_pos _).le]
    exact ⟨rfl, rfl⟩
  arccos_half u h := by
    have h : -1 ≤ u ∧ u ≤ 1 := h
    have h0 := Real.arccos_nonneg u
    have h1 := Real.arccos_le_pi u
    have h4 := Real.cos_arccos h.1 h.2
    have h2 := Real.cos_two_mul (Real.arccos u * 2⁻¹)
    have h3 := Real.sin_sq_add_cos_sq (Real.arccos u * 2⁻¹)
    rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, h4] at h2
    refine ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by linarith [h.2]⟩,
      ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by linarith [h.1]⟩, ?_⟩
    change √(1 - u) = √2 * Real.sin _ ∧ √(1 + u) = √2 * Real.cos _
    rw [show 1 - u = 2 * Real.sin (Real.arccos u * 2⁻¹) ^ 2 by linarith,
      show 1 + u = 2 * Real.cos (Real.arccos u * 2⁻¹) ^ 2 by linarith,
      Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le,
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      Real.sqrt_sq (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))]
    exact ⟨rfl, rfl⟩

theorem complex_sqrt_eq_half_arccosh {u : ℂ} (h : u - 1 ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt (-1 + u) = ComplexFunctions.sqrt 2 * Complex.sinh (ComplexFunctions.arccosh u * 2⁻¹) ∧
      ComplexFunctions.sqrt (1 + u) = ComplexFunctions.sqrt 2 * Complex.cosh (ComplexFunctions.arccosh u * 2⁻¹) := by
  have hα := complex_sqrt_re_pos h
  have hβ := complex_sqrt_re_pos (ComplexArccosh.add_one_mem_slitPlane_of_sub_one_mem h)
  have e1 := SymbolicDerivative.FnC.sqrt_sq (u - 1)
  have e2 := SymbolicDerivative.FnC.sqrt_sq (u + 1)
  have e3 := SymbolicDerivative.FnC.sqrt_sq 2
  have e4 := complex_sqrt_two
  have e5 : (0 : ℝ) < √2 := by positivity
  have h1 := (ComplexArccosh.exp_arccosh u).1
  have h0 : Complex.log (Complex.exp (ComplexFunctions.arccosh u)) = ComplexFunctions.arccosh u := by rw [h1]; rfl
  rw [sub_eq_neg_add] at hα e1 h1
  rw [add_comm u 1] at hβ e2 h1
  generalize ComplexFunctions.sqrt (-1 + u) = α at *
  generalize ComplexFunctions.sqrt (1 + u) = β at *
  have hs : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by rw [h] at e3; norm_num at e3
  have hw : 0 < ((α + β) * (ComplexFunctions.sqrt 2)⁻¹).re := by
    rw [e4, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.add_re]; positivity
  have h2 : Complex.exp (ComplexFunctions.arccosh u * 2⁻¹) = (α + β) * (ComplexFunctions.sqrt 2)⁻¹ := by
    have h3 : ((α + β) * (ComplexFunctions.sqrt 2)⁻¹) ^ 2 = Complex.exp (ComplexFunctions.arccosh u) := by
      rw [h1]; field_simp; linear_combination e1 + e2 - (u + α * β) * e3
    rw [← complex_sqrt_unique hw h3, ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      h0]
  have h3 : Complex.exp (-(ComplexFunctions.arccosh u * 2⁻¹)) = (β - α) * (ComplexFunctions.sqrt 2)⁻¹ := by
    rw [Complex.exp_neg, h2]
    refine inv_eq_of_mul_eq_one_right ?_
    field_simp
    linear_combination e2 - e1 - e3
  rw [Complex.sinh, Complex.cosh, h2, h3]
  constructor <;> field_simp <;> ring

theorem complex_arcsin_re_mem_Ioo {u : ℂ} (h : 1 - u ^ 2 ∈ Complex.slitPlane) :
    (ComplexFunctions.arcsin u).re ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hs := complex_sqrt_re_pos h
  have e := SymbolicDerivative.FnC.sqrt_sq (1 - u ^ 2)
  rw [ComplexFunctions.arcsin]
  generalize ComplexFunctions.sqrt (1 - u ^ 2) = s at *
  have h1 : (Complex.I * u + s) * (-(Complex.I * u) + s) = 1 := by
    linear_combination e - u ^ 2 * Complex.I_sq
  have h2 : 0 < (Complex.I * u + s).re := by
    have h3 := eq_inv_of_mul_eq_one_right h1
    have h4 := congrArg Complex.re h3
    rw [Complex.inv_re] at h4
    by_contra hn
    rw [not_lt] at hn
    have h5 := div_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg (Complex.I * u + s))
    rw [← h4] at h5
    simp only [Complex.add_re, Complex.neg_re] at hn h5
    linarith
  have h3 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h2)
  have h4 : (-Complex.I * Complex.log (Complex.I * u + s)).re = (Complex.I * u + s).arg := by
    simp [Complex.log_im]
  rw [h4]
  exact abs_lt.1 h3

theorem complex_cos_re_pos {z : ℂ} (h : z.re ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (Complex.cos z).re := by
  rw [Complex.cos_eq]
  have := Real.cos_pos_of_mem_Ioo h
  have := Real.cosh_pos z.im
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul]
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, sub_zero]
  positivity

theorem complex_sqrt_eq_half_arccos {u : ℂ} (h : 1 - u ^ 2 ∈ Complex.slitPlane) :
    (1 - u ∈ Complex.slitPlane ∧ 1 + u ∈ Complex.slitPlane) ∧
    ComplexFunctions.sqrt (1 - u) = ComplexFunctions.sqrt 2 * Complex.sin (ComplexFunctions.arccos u * 2⁻¹) ∧
      ComplexFunctions.sqrt (1 + u) = ComplexFunctions.sqrt 2 * Complex.cos (ComplexFunctions.arccos u * 2⁻¹) := by
  have hr := complex_arcsin_re_mem_Ioo h
  have hc : Complex.cos (ComplexFunctions.arccos u) = u := InverseFunctionValueLaws.complex.cos_arccos u h
  have e3 := SymbolicDerivative.FnC.sqrt_sq 2
  have e4 := complex_sqrt_two
  have e5 : (0 : ℝ) < √2 := by positivity
  have hθ : (ComplexFunctions.arccos u * 2⁻¹).re = Real.pi / 4 - (ComplexFunctions.arcsin u).re / 2 := by
    rw [ComplexFunctions.arccos, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
      Complex.sub_re, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    ring
  have h1 : 0 < (Complex.cos (ComplexFunctions.arccos u * 2⁻¹)).re :=
    complex_cos_re_pos (by rw [hθ]; constructor <;> linarith [hr.1, hr.2])
  have h2 : 0 < (Complex.sin (ComplexFunctions.arccos u * 2⁻¹)).re := by
    rw [← Complex.cos_pi_div_two_sub]
    refine complex_cos_re_pos ?_
    rw [Complex.sub_re, hθ, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    constructor <;> linarith [hr.1, hr.2]
  have h3 := Complex.cos_two_mul (ComplexFunctions.arccos u * 2⁻¹)
  have h4 := Complex.sin_sq_add_cos_sq (ComplexFunctions.arccos u * 2⁻¹)
  rw [mul_comm 2 (_ * _), inv_mul_cancel_right₀ two_ne_zero, hc] at h3
  have k1 : 0 < (ComplexFunctions.sqrt 2 * Complex.sin (ComplexFunctions.arccos u * 2⁻¹)).re := by
    rw [e4, Complex.re_ofReal_mul]; positivity
  have k2 : 0 < (ComplexFunctions.sqrt 2 * Complex.cos (ComplexFunctions.arccos u * 2⁻¹)).re := by
    rw [e4, Complex.re_ofReal_mul]; positivity
  have j1 : (ComplexFunctions.sqrt 2 * Complex.sin (ComplexFunctions.arccos u * 2⁻¹)) ^ 2 = 1 - u := by
    rw [mul_pow, e3]; linear_combination 2 * h4 + h3
  have j2 : (ComplexFunctions.sqrt 2 * Complex.cos (ComplexFunctions.arccos u * 2⁻¹)) ^ 2 = 1 + u := by
    rw [mul_pow, e3]; linear_combination -h3
  exact ⟨⟨j1 ▸ sq_mem_slitPlane_of_re_pos k1, j2 ▸ sq_mem_slitPlane_of_re_pos k2⟩, complex_sqrt_unique k1 j1,
    complex_sqrt_unique k2 j2⟩

theorem HalfPowerDerivativeLaws.complex (E : HeadInterpretation ℂ) :
    HalfPowerDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  fn := TrigAndExpLaws.complexWithHeads E
  pos := PositivityLaws.complex E
  sign := SignSymmetryLaws.complex E
  inv := ⟨InverseFunctionDerivativeLaws.complex.root_sq, InverseFunctionDerivativeLaws.complex.root, InverseFunctionDerivativeLaws.complex.root_nhds,
    InverseFunctionDerivativeLaws.complex.arctanh_ne, InverseFunctionDerivativeLaws.complex.arctanh, InverseFunctionDerivativeLaws.complex.arctanh_nhds,
    InverseFunctionDerivativeLaws.complex.arcsinh_root, InverseFunctionDerivativeLaws.complex.arcsinh, InverseFunctionDerivativeLaws.complex.arcsinh_nhds,
    InverseFunctionDerivativeLaws.complex.arccos_iff, InverseFunctionDerivativeLaws.complex.arcsin_root, InverseFunctionDerivativeLaws.complex.arcsin,
    InverseFunctionDerivativeLaws.complex.arccos, InverseFunctionDerivativeLaws.complex.arcsin_nhds, InverseFunctionDerivativeLaws.complex.arcsin_ne⟩
  val := ⟨InverseFunctionValueLaws.complex.sin_arcsin, InverseFunctionValueLaws.complex.cos_arcsin, InverseFunctionValueLaws.complex.cos_arccos,
    InverseFunctionValueLaws.complex.sin_arccos, InverseFunctionValueLaws.complex.sinh_arcsinh, InverseFunctionValueLaws.complex.cosh_arcsinh,
    InverseFunctionValueLaws.complex.arctanh_ln⟩
  ch := ⟨ArccoshDerivativeLaws.complex.zero, ArccoshDerivativeLaws.complex.root, ArccoshDerivativeLaws.complex.arccosh,
    ArccoshDerivativeLaws.complex.nhds, ArccoshDerivativeLaws.complex.ne⟩
  chv := ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩
  radicand_ne f f' t hf h h0 := by
    obtain ⟨s, hs, ho, ht⟩ := eventually_nhds_iff.1 hf
    have h1 : DifferentiableOn ℂ f s := fun v hv =>
      (hs v hv).differentiableAt.differentiableWithinAt
    have h2 := (h1.analyticAt (ho.mem_nhds ht)).hasStrictDerivAt
    rw [hf.self_of_nhds.deriv] at h2
    exact Complex.slitPlane_ne_zero (slitPlane_of_eventually_defined h2 (h.mono fun _ h => h.2)
      fun _ => h0)
  neg_one h := by
    have h : (-1 : ℂ) - 1 ∈ Complex.slitPlane := h
    rw [Complex.mem_slitPlane_iff] at h
    norm_num at h
  pi_pos := ⟨rfl, Complex.ofReal_im _, by
    change (0 : ℂ).re < (Real.pi : ℂ).re; simpa using Real.pi_pos⟩
  lt_ne c h e := by
    have h : (0 : ℂ).re < c.re := h.2.2
    simp [e] at h
  root_pos := (SquareRootLaws.complex E).pos
  root_mul c u hc hu := by
    obtain ⟨-, h1, h2⟩ := hc
    obtain ⟨-, h3, h4⟩ := hu
    have h2 : 0 < c.re := h2
    have h4 : 0 < u.re := h4
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.re, Complex.ext rfl (by simpa using h1)⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = s := ⟨u.re, Complex.ext rfl (by simpa using h3)⟩
    exact Complex.mul_cpow_ofReal_nonneg h2.le h4.le _
  not_int := three_half_ne_int
  three_half u h := by
    have h : u ∈ Complex.slitPlane := h.resolve_right fun h => h.2.elim three_half_ne_int
    refine ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩, ?_⟩
    change u ^ (3 * 2⁻¹ : ℂ) = u * u ^ (2⁻¹ : ℂ)
    rw [show (3 * 2⁻¹ : ℂ) = 1 + 2⁻¹ by norm_num,
      Complex.cpow_add _ _ (Complex.slitPlane_ne_zero h), Complex.cpow_one]
  three_half_pos c h := .inl (Complex.mem_slitPlane_iff.2 (.inl h.2.2))
  arccosh_half _ h := complex_sqrt_eq_half_arccosh h
  arccos_half _ h := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := complex_sqrt_eq_half_arccos h
    exact ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h1⟩,
      ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h2⟩, h3⟩

/-! ### The common part -/

namespace HalfAnglePairLaws

variable {e f σ d t a b g h R' : 𝕜} {θ p q R G : 𝕜 → 𝕜}

theorem two_ne_zero_of_laws (C : HalfPowerDerivativeLaws I P) : (2 : 𝕜) ≠ 0 := fun h => by simpa [h] using C.fn.half

end HalfAnglePairLaws

/-! ### The special functions -/

section special

variable {a b c k m t x R' u' : 𝕜} {R u G GE GEi GS GC : 𝕜 → 𝕜} {D : Set 𝕜} {f : 𝕜 → 𝕜}
  {s : OpenMathSymbol}

theorem HalfPowerDerivativeLaws.two_pos (C : HalfPowerDerivativeLaws I P) : I.lt 0 2 := by
  have := (C.sign.lt_int 0 2).2 (by norm_num)
  simpa using this

end special

end OSR.Toolkit
