module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.PolyLog
import OSR.ComplexArctan
import OSR.SymbolicDerivative.ComplexLaws
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.UniqueSquareRoots

/-! # Functions of `√(1 + u) / √(1 - u)`, over ℂ

For `y = √(1 + u) / √(1 - u)`, off the branch cut of `√(1 - u²)`: `y` has a positive real part and
`y'/y = u' / (1 - u²)`. The derivatives of `arctan y` and `Li₂(∓i y)`, and of `arctanh y` and
`Li₂(∓y)`, follow. -/

@[expose] public section

noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If `p² + q² = 2` and both real parts are positive, so are those of `p / q` and `p q`. -/
theorem re_div_and_re_mul_pos_of_sq_add_sq {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) (h : p ^ 2 + q ^ 2 = 2) :
    0 < (p * q⁻¹).re ∧ 0 < (p * q).re := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat] at h1 h2
  have h0 : 0 < Complex.normSq q := Complex.normSq_pos.2 fun h => by simp [h] at hq
  rw [Complex.mul_re, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  generalize p.re = a, p.im = b, q.re = c, q.im = d at *
  have h3 : a * b = -(c * d) := by linarith
  have h4 : (a ^ 2 + c ^ 2) * (c ^ 2 - b ^ 2) = 2 * c ^ 2 := by
    linear_combination c ^ 2 * h1 - (a * b - c * d) * h3
  have h5 : 0 < c ^ 2 - b ^ 2 := by
    by_contra h6
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg c)) (neg_nonneg.2 (not_lt.1 h6)),
      pow_pos hq 2]
  have h7 : c * (a * c + b * d) = a * (c ^ 2 - b ^ 2) := by linear_combination b * h3
  have h8 : c * (a * c - b * d) = a * (c ^ 2 + b ^ 2) := by linear_combination -b * h3
  have h9 : 0 < a * c + b * d := pos_of_mul_pos_right (h7 ▸ mul_pos hp h5) hq.le
  refine ⟨?_, pos_of_mul_pos_right (h8 ▸ mul_pos hp (by positivity)) hq.le⟩
  rw [show a * (c / Complex.normSq q) - b * (-d / Complex.normSq q) =
    (a * c + b * d) / Complex.normSq q by ring]
  exact div_pos h9 h0

theorem complex_sqrt_sq (z : ℂ) : ComplexFunctions.sqrt z ^ 2 = z := by simp [ComplexFunctions.sqrt]

/-- `ln (1 + i y) - ln (1 - i y) = 2 i arctan y`, for `Re y > 0`. -/
theorem complex_log_sub_log_eq_arctan {y : ℂ} (h : 0 < y.re) :
    Complex.log (1 + Complex.I * y) - Complex.log (1 - Complex.I * y) =
      2 * Complex.I * Complex.arctan y := by
  have i1 : (1 + Complex.I * y).im = y.re := by simp
  have i2 : (1 - Complex.I * y).im = -y.re := by simp
  have r1 : (1 + Complex.I * y).re = 1 - y.im := by simp; ring
  have r2 : (1 - Complex.I * y).re = 1 + y.im := by simp
  have n1 : 1 + Complex.I * y ≠ 0 := fun e => by rw [e] at i1; simp at i1; linarith
  have n2 : 1 - Complex.I * y ≠ 0 := fun e => by rw [e] at i2; simp at i2; linarith
  have e : Complex.exp (Complex.log (1 + Complex.I * y) - Complex.log (1 - Complex.I * y)) =
      (1 + y * Complex.I) / (1 - y * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_log n1, Complex.exp_log n2, mul_comm y]
  have a1 : 0 < Complex.arg (1 + Complex.I * y) :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (i1 ▸ h.le)) fun h0 => by
      have := (Complex.arg_eq_zero_iff.1 h0.symm).2
      rw [i1] at this; linarith
  have a2 : Complex.arg (1 - Complex.I * y) < 0 := Complex.arg_neg_iff.2 (by rw [i2]; linarith)
  have a3 := Complex.arg_le_pi (1 + Complex.I * y)
  have a4 := Complex.neg_pi_lt_arg (1 - Complex.I * y)
  have a5 : Complex.arg (1 + Complex.I * y) - Complex.arg (1 - Complex.I * y) ≤ Real.pi := by
    by_contra h5
    have h6 : Real.sin (Complex.arg (1 + Complex.I * y) - Complex.arg (1 - Complex.I * y)) < 0 := by
      rw [← neg_pos, ← Real.sin_sub_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg n1, Complex.cos_arg n2, i1,
      i2, r1, r2] at h6
    have p1 := norm_pos_iff.2 n1
    have p2 := norm_pos_iff.2 n2
    rw [show y.re / ‖1 + Complex.I * y‖ * ((1 + y.im) / ‖1 - Complex.I * y‖) -
      (1 - y.im) / ‖1 + Complex.I * y‖ * (-y.re / ‖1 - Complex.I * y‖) =
        2 * y.re / (‖1 + Complex.I * y‖ * ‖1 - Complex.I * y‖) by field_simp; ring] at h6
    exact absurd h6 (not_lt.2 (by positivity))
  rw [Complex.arctan, ← e, Complex.log_exp]
  · linear_combination (Complex.log (1 + Complex.I * y) - Complex.log (1 - Complex.I * y)) *
      Complex.I_sq
  all_goals
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [Real.pi_pos]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {i t : 𝕜}

/-- `√(1 + u)` and `√(1 - u)` are defined and not zero. -/
def OffRootCuts (I : FieldInterpretation 𝕜) (u : 𝕜) : Prop :=
  (I.rootDefined (1 + u) 2 ∧ I.root (1 + u) 2 ≠ 0) ∧
    (I.rootDefined (1 + -u) 2 ∧ I.root (1 + -u) 2 ≠ 0)

/-- `√(1 + u) / √(1 - u)`. -/
def sqrtRatio (I : FieldInterpretation 𝕜) (u : 𝕜) : 𝕜 := I.root (1 + u) 2 * (I.root (1 + -u) 2)⁻¹

/-- What the integrals with `y = √(1 + u) / √(1 - u)` use; `i` is the imaginary unit. -/
structure SqrtRatioDerivativeLaws (I : FieldInterpretation 𝕜) (L : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) (i : 𝕜) : Prop where
  i_sq : i ^ 2 = -1
  split : ∀ d u, I.lt 0 d → I.rootDefined (d * (1 - u ^ 2)) 2 → I.root (d * (1 - u ^ 2)) 2 ≠ 0 →
    (I.rootDefined d 2 ∧ I.root d 2 ≠ 0) ∧ OffRootCuts I u ∧
      I.root (d * (1 - u ^ 2)) 2 = I.root d 2 * (I.root (1 + u) 2 * I.root (1 + -u) 2)
  arctan : ∀ u, OffRootCuts I u → I.arctanDefined (sqrtRatio I u) ∧
    HasDerivAt I.arctan (1 + sqrtRatio I u ^ 2)⁻¹ (sqrtRatio I u) ∧
    -(i * sqrtRatio I u) ∈ D ∧ i * sqrtRatio I u ∈ D ∧
    L 1 (-(i * sqrtRatio I u)) - L 1 (i * sqrtRatio I u) = -(2 * i * I.arctan (sqrtRatio I u))
  arctan_at : ∀ u, OffRootCuts I (i * u) → HasDerivAt I.arctan (1 + u ^ 2)⁻¹ u
  arctanh : ∀ u, OffRootCuts I u → I.fnDefined .arctanh (-u)⁻¹ → u ≠ 0 →
    I.fnDefined .arctanh (sqrtRatio I u) ∧ -sqrtRatio I u ∈ D ∧ sqrtRatio I u ∈ D ∧
    L 1 (-sqrtRatio I u) - L 1 (sqrtRatio I u) = -(2 * I.fn .arctanh (sqrtRatio I u))

theorem SqrtRatioDerivativeLaws.complex (E : HeadInterpretation ℂ) {L : ℂ → ℂ → ℂ} {D : Set ℂ}
    (pl : PolyLogDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) L D) (hL : D = Heads.polyLogPlane) :
    SqrtRatioDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) L D Complex.I := by
  subst hL
  have hd : ∀ z : ℂ, z ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 :=
    fun z h => ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩
  have hs : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 → ComplexFunctions.sqrt z ≠ 0 →
      z ∈ Complex.slitPlane := fun z h h0 => h.2.resolve_right fun e => h0 (by
    simp [e, ComplexFunctions.sqrt])
  have hr : ∀ u, OffRootCuts (FieldInterpretation.complex.withHeadInterpretation E) u →
      (1 + -u ∈ Complex.slitPlane) ∧ 0 < (sqrtRatio (FieldInterpretation.complex.withHeadInterpretation E) u).re ∧
        sqrtRatio (FieldInterpretation.complex.withHeadInterpretation E) u ^ 2 = (1 + u) * (1 + -u)⁻¹ := fun u h => by
    have h1 := hs _ h.1.1 h.1.2
    have h2 := hs _ h.2.1 h.2.2
    refine ⟨h2, (re_div_and_re_mul_pos_of_sq_add_sq (complex_sqrt_re_pos h1) (complex_sqrt_re_pos h2) ?_).1, ?_⟩
    · rw [complex_sqrt_sq, complex_sqrt_sq]; ring
    · change (ComplexFunctions.sqrt _ * (ComplexFunctions.sqrt _)⁻¹) ^ 2 = _
      rw [mul_pow, inv_pow, complex_sqrt_sq, complex_sqrt_sq]
  refine ⟨Complex.I_sq, fun d u h1 h2 h3 => ?_, fun u h => ?_, fun u h => ?_,
    fun u h h1 h0 => ?_⟩
  · obtain ⟨-, him, hre⟩ := h1
    have hre : 0 < d.re := hre
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, d = r := ⟨d.re, Complex.ext rfl (by simpa using him)⟩
    rw [Complex.ofReal_re] at hre
    have h4 := hs _ h2 h3
    have h5 : ∀ w : ℂ, w ^ 2 = u ^ 2 → 1 + w ∈ Complex.slitPlane := fun w hw => by
      refine Complex.mem_slitPlane_iff_not_le_zero.2 fun h => ?_
      obtain ⟨s, hs⟩ : ∃ s : ℝ, w = s := ⟨w.re, Complex.ext rfl (by
        have := (Complex.le_def.1 h).2; simpa using this)⟩
      subst hs
      have h6 : 1 + s ≤ 0 := by exact_mod_cast h
      rw [← hw, show (r : ℂ) * (1 - (s : ℂ) ^ 2) = ((r * (1 - s ^ 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_mem_slitPlane] at h4
      nlinarith [pos_of_mul_pos_right h4 hre.le]
    have g1 := h5 u rfl
    have g2 := h5 (-u) (neg_sq u)
    have hr0 : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hre
    have ne : ∀ z : ℂ, z ∈ Complex.slitPlane → ComplexFunctions.sqrt z ≠ 0 := fun z hz e => by
      have := complex_sqrt_re_pos hz
      rw [e] at this
      exact lt_irrefl _ this
    refine ⟨⟨hd _ hr0, ne _ hr0⟩, ⟨⟨hd _ g1, ne _ g1⟩, ⟨hd _ g2, ne _ g2⟩⟩, ?_⟩
    have g3 := (re_div_and_re_mul_pos_of_sq_add_sq (complex_sqrt_re_pos g1) (complex_sqrt_re_pos g2)
      (by rw [complex_sqrt_sq, complex_sqrt_sq]; ring)).2
    have g4 : ComplexFunctions.sqrt (r : ℂ) = (√r : ℝ) :=
      complex_sqrt_unique (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.2 hre)
        (by rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le])
    refine complex_sqrt_unique ?_ ?_
    · change 0 < (ComplexFunctions.sqrt _ * _).re
      rw [g4, Complex.re_ofReal_mul]
      exact mul_pos (Real.sqrt_pos.2 hre) g3
    · change (ComplexFunctions.sqrt _ * (ComplexFunctions.sqrt _ * ComplexFunctions.sqrt _)) ^ 2 = _
      rw [mul_pow, mul_pow, complex_sqrt_sq, complex_sqrt_sq, complex_sqrt_sq]
      ring
  · obtain ⟨h2, h3, -⟩ := hr u h
    generalize sqrtRatio (FieldInterpretation.complex.withHeadInterpretation E) u = y at *
    have m1 : -(Complex.I * y) ∈ Heads.polyLogPlane := .inl (by simpa using h3.ne')
    have m2 : Complex.I * y ∈ Heads.polyLogPlane := .inl (by simpa using h3.ne')
    refine ⟨(SymbolicDerivative.DerivativeLaws.complex.arctanOpen y (.inl h3.ne')).self_of_nhds, ?_, m1, m2, ?_⟩
    · have := (hasStrictDerivAt_complex_arctan (.inl h3.ne')).hasDerivAt
      rwa [one_div] at this
    · rw [pl.one _ m1, pl.one _ m2, show 1 - -(Complex.I * y) = 1 + Complex.I * y by ring]
      change -Complex.log _ - -Complex.log _ = -(2 * Complex.I * Complex.arctan y)
      linear_combination -complex_log_sub_log_eq_arctan h3
  · have h1 := hs _ h.1.1 h.1.2
    have h2 := hs _ h.2.1 h.2.2
    have h3 : u.re ≠ 0 ∨ (-1 < u.im ∧ u.im < 1) := by
      by_contra h3
      push Not at h3
      obtain ⟨h4, h5⟩ := h3
      have h6 : Complex.I * u = ((-u.im : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h4])
      rw [h6, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_mem_slitPlane] at h1
      rw [h6, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_add,
        Complex.ofReal_mem_slitPlane] at h2
      linarith [h5 (by linarith)]
    have := (hasStrictDerivAt_complex_arctan h3).hasDerivAt
    rwa [one_div] at this
  · obtain ⟨h2, h3, h4⟩ := hr u h
    have h5 : ∀ r : ℝ, sqrtRatio (FieldInterpretation.complex.withHeadInterpretation E) u = r → r < 1 := fun r hy => by
      by_contra h6
      rw [hy] at h4
      have h7 := Complex.slitPlane_ne_zero h2
      have h8 : (1 + (r : ℂ) ^ 2) * u = r ^ 2 - 1 := by
        field_simp at h4
        linear_combination -h4
      have h9 : (0 : ℝ) < 1 + r ^ 2 := by positivity
      have h9' : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h9.ne'
      obtain rfl : u = ((r ^ 2 - 1) / (1 + r ^ 2) : ℝ) := by
        push_cast
        rw [eq_div_iff h9']
        linear_combination h8
      have h10 : (r ^ 2 - 1) / (1 + r ^ 2) ≠ 0 := by exact_mod_cast h0
      have h11 : 0 < (r ^ 2 - 1) / (1 + r ^ 2) :=
        lt_of_le_of_ne (div_nonneg (by nlinarith [not_lt.1 h6]) h9.le) h10.symm
      have h12 : (r ^ 2 - 1) / (1 + r ^ 2) < 1 := (div_lt_one h9).2 (by linarith)
      have h13 := h1.1
      generalize (r ^ 2 - 1) / (1 + r ^ 2) = s at *
      have h14 : 1 + (-(s : ℂ))⁻¹ ∈ Complex.slitPlane := h13
      rw [show 1 + (-(s : ℂ))⁻¹ = ((1 + (-s)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_mem_slitPlane, inv_neg] at h14
      linarith [(one_lt_inv₀ h11).2 h12]
    generalize sqrtRatio (FieldInterpretation.complex.withHeadInterpretation E) u = y at *
    have m0 : y.im ≠ 0 ∨ y.re < 1 := by
      by_cases h6 : y.im = 0
      · exact .inr (h5 y.re (Complex.ext rfl (by simpa using h6)))
      · exact .inl h6
    have m1 : -y ∈ Heads.polyLogPlane := .inr (by simp; linarith)
    have hy : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh y := by
      refine ⟨Complex.mem_slitPlane_iff.2 (.inl (by simp; linarith)),
        Complex.mem_slitPlane_iff.2 (m0.symm.imp (fun h => ?_) fun h => ?_)⟩
      · simpa using h
      · simpa using h
    refine ⟨hy, m1, m0, ?_⟩
    rw [pl.one _ m1, pl.one _ m0]
    change -Complex.log _ - -Complex.log _ =
      -(2 * ((Complex.log (1 + y) - Complex.log (1 - y)) / 2))
    rw [sub_neg_eq_add]
    ring

/-- `y'/y` for `y = √(1 + κ x) / √(1 - κ x)`. -/
theorem hasDerivAt_sqrtRatio (ic : InverseFunctionDerivativeLaws I) (h2 : (2 : 𝕜) ≠ 0) {κ : 𝕜} (h : OffRootCuts I (κ * t)) :
    HasDerivAt (fun v => sqrtRatio I (κ * v))
        (sqrtRatio I (κ * t) * (κ * (1 - (κ * t) ^ 2)⁻¹)) t ∧
      sqrtRatio I (κ * t) ≠ 0 ∧ 1 - (κ * t) ^ 2 ≠ 0 ∧
      sqrtRatio I (κ * t) ^ 2 * (1 + -(κ * t)) = 1 + κ * t ∧
      sqrtRatio I (κ * t) * (1 + -(κ * t)) = I.root (1 + κ * t) 2 * I.root (1 + -(κ * t)) 2 := by
  obtain ⟨⟨d1, n1⟩, d2, n2⟩ := h
  have s1 := ic.root_sq _ d1
  have s2 := ic.root_sq _ d2
  have z1 : 1 + κ * t ≠ 0 := s1 ▸ pow_ne_zero 2 n1
  have z2 : 1 + -(κ * t) ≠ 0 := s2 ▸ pow_ne_zero 2 n2
  have hz : 1 - (κ * t) ^ 2 ≠ 0 := by
    rw [show 1 - (κ * t) ^ 2 = (1 + κ * t) * (1 + -(κ * t)) by ring]; exact mul_ne_zero z1 z2
  have e1 := HasDerivAt.comp t (h₂ := fun w => I.root w 2) (h := fun v => 1 + κ * v)
    (ic.root _ d1 z1) (hasDerivAt_const_add_const_mul_id 1 κ t)
  have e2 := HasDerivAt.comp t (h₂ := fun w => I.root w 2) (h := fun v => 1 + -(κ * v))
    (ic.root _ d2 z2) ((hasDerivAt_const_mul_self (b := κ)).fun_neg.const_add 1)
  unfold sqrtRatio
  refine ⟨(e1.fun_mul (e2.fun_inv n2)).congr_deriv ?_, mul_ne_zero n1 (inv_ne_zero n2), hz, ?_, ?_⟩
  · rw [show 1 - (κ * t) ^ 2 = (1 + κ * t) * (1 + -(κ * t)) by ring]
    simp only [Function.comp_apply]
    rw [mul_inv]
    generalize I.root (1 + κ * t) 2 = p at *
    generalize I.root (1 + -(κ * t)) 2 = q at *
    rw [← s1, ← s2]
    have h4 : p ^ 2 + q ^ 2 = 2 := by rw [s1, s2]; ring
    field_simp
    linear_combination κ * h4
  · generalize I.root (1 + κ * t) 2 = p at *
    generalize I.root (1 + -(κ * t)) 2 = q at *
    rw [← s1, ← s2]; field_simp
  · generalize I.root (1 + -(κ * t)) 2 = q at *
    rw [← s2]; field_simp

/-- `arctan y` and `Li₂(-i y) - Li₂(i y)`. -/
theorem SqrtRatioDerivativeLaws.hasDerivAt_arctan_and_polylog_sqrtRatio (R : SqrtRatioDerivativeLaws I L D i) (pl : PolyLogDerivativeLaws I L D)
    (ic : InverseFunctionDerivativeLaws I) (h2 : (2 : 𝕜) ≠ 0) {κ : 𝕜} (h : OffRootCuts I (κ * t)) :
    HasDerivAt (fun v => I.arctan (sqrtRatio I (κ * v)))
        (κ * 2⁻¹ * (I.root (1 + κ * t) 2 * I.root (1 + -(κ * t)) 2)⁻¹) t ∧
      HasDerivAt (fun v => L 2 (-(i * sqrtRatio I (κ * v))) - L 2 (i * sqrtRatio I (κ * v)))
        (-(2 * i * I.arctan (sqrtRatio I (κ * t)) * (κ * (1 - (κ * t) ^ 2)⁻¹))) t := by
  obtain ⟨d, n, hz, e1, e2⟩ := hasDerivAt_sqrtRatio ic h2 h
  obtain ⟨-, d1, m1, m2, e3⟩ := R.arctan _ h
  have hi : i ≠ 0 := fun e => by have := R.i_sq; simp [e] at this
  have q := hz
  rw [show 1 - (κ * t) ^ 2 = (1 + κ * t) * (1 + -(κ * t)) by ring] at q
  have q1 := left_ne_zero_of_mul q
  have q2 := right_ne_zero_of_mul q
  constructor
  · refine (d1.comp t d).congr_deriv ?_
    rw [← e2, show 1 + sqrtRatio I (κ * t) ^ 2 = 2 * (1 + -(κ * t))⁻¹ by
      field_simp; linear_combination e1]
    generalize sqrtRatio I (κ * t) = y at *
    rw [show 1 - (κ * t) ^ 2 = y ^ 2 * (1 + -(κ * t)) ^ 2 by
      linear_combination -(1 + -(κ * t)) * e1]
    field_simp
  · have g1 := pl.comp (s := 1) (w := fun v => -(i * sqrtRatio I (κ * v)))
      (ρ := κ * (1 - (κ * t) ^ 2)⁻¹) m1 (neg_ne_zero.2 (mul_ne_zero hi n))
      ((d.const_mul i).fun_neg.congr_deriv (by ring))
    have g2 := pl.comp (s := 1) (w := fun v => i * sqrtRatio I (κ * v))
      (ρ := κ * (1 - (κ * t) ^ 2)⁻¹) m2 (mul_ne_zero hi n) ((d.const_mul i).congr_deriv (by ring))
    rw [one_add_one_eq_two] at g1 g2
    exact (g1.fun_sub g2).congr_deriv (by linear_combination κ * (1 - (κ * t) ^ 2)⁻¹ * e3)

/-- What `hasDerivAt_arctanh_and_polylog_sqrtRatio` uses of `y = √(1 + u) / √(1 - u)`: `arctanh` and `Li₂` are defined at `±y`. -/
def ArctanhDefinedAtSqrtRatio (I : FieldInterpretation 𝕜) (L : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) (u : 𝕜) : Prop :=
  I.fnDefined .arctanh (sqrtRatio I u) ∧ -sqrtRatio I u ∈ D ∧ sqrtRatio I u ∈ D ∧
    L 1 (-sqrtRatio I u) - L 1 (sqrtRatio I u) = -(2 * I.fn .arctanh (sqrtRatio I u))

/-- `arctanh y` and `Li₂(-y) - Li₂(y)`. -/
theorem ArctanhDefinedAtSqrtRatio.hasDerivAt_arctanh_and_polylog_sqrtRatio (pl : PolyLogDerivativeLaws I L D)
    (ic : InverseFunctionDerivativeLaws I) (h2 : (2 : 𝕜) ≠ 0) {κ : 𝕜} (h : OffRootCuts I (κ * t))
    (ha : ArctanhDefinedAtSqrtRatio I L D (κ * t)) (h0 : κ * t ≠ 0) :
    HasDerivAt (fun v => I.fn .arctanh (sqrtRatio I (κ * v)))
        (-(2⁻¹ * t⁻¹ * (I.root (1 + κ * t) 2 * I.root (1 + -(κ * t)) 2)⁻¹)) t ∧
      HasDerivAt (fun v => L 2 (-sqrtRatio I (κ * v)) - L 2 (sqrtRatio I (κ * v)))
        (-(2 * I.fn .arctanh (sqrtRatio I (κ * t)) * (κ * (1 - (κ * t) ^ 2)⁻¹))) t := by
  obtain ⟨d, n, hz, e1, e2⟩ := hasDerivAt_sqrtRatio ic h2 h
  obtain ⟨d1, m1, m2, e3⟩ := ha
  have q := hz
  rw [show 1 - (κ * t) ^ 2 = (1 + κ * t) * (1 + -(κ * t)) by ring] at q
  have q1 := left_ne_zero_of_mul q
  have q2 := right_ne_zero_of_mul q
  have k0 := left_ne_zero_of_mul h0
  have t0 := right_ne_zero_of_mul h0
  constructor
  · refine ((ic.arctanh _ d1).comp t d).congr_deriv ?_
    rw [← e2, show 1 - sqrtRatio I (κ * t) ^ 2 = -(2 * (κ * t)) * (1 + -(κ * t))⁻¹ by
      field_simp; linear_combination -e1]
    generalize sqrtRatio I (κ * t) = y at *
    rw [show 1 - (κ * t) ^ 2 = y ^ 2 * (1 + -(κ * t)) ^ 2 by
      linear_combination -(1 + -(κ * t)) * e1]
    field_simp
  · have g1 := pl.comp (s := 1) (w := fun v => -sqrtRatio I (κ * v))
      (ρ := κ * (1 - (κ * t) ^ 2)⁻¹) m1 (neg_ne_zero.2 n) (d.fun_neg.congr_deriv (by ring))
    have g2 := pl.comp (s := 1) (w := fun v => sqrtRatio I (κ * v)) m2 n d
    rw [one_add_one_eq_two] at g1 g2
    exact (g1.fun_sub g2).congr_deriv (by linear_combination κ * (1 - (κ * t) ^ 2)⁻¹ * e3)

/-- `arctanh y` and `Li₂(-y) - Li₂(y)`. -/
theorem SqrtRatioDerivativeLaws.hasDerivAt_arctanh_and_polylog_sqrtRatio (R : SqrtRatioDerivativeLaws I L D i) (pl : PolyLogDerivativeLaws I L D)
    (ic : InverseFunctionDerivativeLaws I) (h2 : (2 : 𝕜) ≠ 0) {κ : 𝕜} (h : OffRootCuts I (κ * t))
    (ha : I.fnDefined .arctanh (-(κ * t))⁻¹) (h0 : κ * t ≠ 0) :
    HasDerivAt (fun v => I.fn .arctanh (sqrtRatio I (κ * v)))
        (-(2⁻¹ * t⁻¹ * (I.root (1 + κ * t) 2 * I.root (1 + -(κ * t)) 2)⁻¹)) t ∧
      HasDerivAt (fun v => L 2 (-sqrtRatio I (κ * v)) - L 2 (sqrtRatio I (κ * v)))
        (-(2 * I.fn .arctanh (sqrtRatio I (κ * t)) * (κ * (1 - (κ * t) ^ 2)⁻¹))) t :=
  ArctanhDefinedAtSqrtRatio.hasDerivAt_arctanh_and_polylog_sqrtRatio pl ic h2 h (R.arctanh _ h ha h0) h0

/-- `√(d + e x²) = √d √(1 + κ x) √(1 - κ x)` near `t`, for `d > 0` and `e = -κ² d`. -/
theorem SqrtRatioDerivativeLaws.near (R : SqrtRatioDerivativeLaws I L D i) (K : PowerDerivativeLaws I P) {d e κ p : 𝕜}
    (hd : I.lt 0 d) (he : e = -(κ ^ 2 * d)) (hr : ∀ᶠ v in 𝓝 t, I.rootDefined (d + e * v ^ 2) 2)
    (hq : ∀ᶠ v in 𝓝 t, ¬I.root (d + e * v ^ 2) 2 = 0 ∨ P.powDefined (I.root (d + e * v ^ 2) 2) p) :
    (I.rootDefined d 2 ∧ I.root d 2 ≠ 0) ∧ (∀ᶠ v in 𝓝 t, OffRootCuts I (κ * v)) ∧
      I.root (d + e * t ^ 2) 2 =
        I.root d 2 * (I.root (1 + κ * t) 2 * I.root (1 + -(κ * t)) 2) := by
  have h : ∀ᶠ v in 𝓝 t, _ := hr.mp (hq.mono fun v h2 h1 => by
    have h3 : I.root (d + e * v ^ 2) 2 ≠ 0 := h2.elim id (K.ne_zero _ _)
    have e1 : d + e * v ^ 2 = d * (1 - (κ * v) ^ 2) := by rw [he]; ring
    rw [e1] at h1 h3
    exact (e1 ▸ R.split d (κ * v) hd h1 h3 : (I.rootDefined d 2 ∧ I.root d 2 ≠ 0) ∧
      OffRootCuts I (κ * v) ∧ I.root (d + e * v ^ 2) 2 =
        I.root d 2 * (I.root (1 + κ * v) 2 * I.root (1 + -(κ * v)) 2)))
  exact ⟨h.self_of_nhds.1, h.mono fun _ h => h.2.1, h.self_of_nhds.2.2⟩

end OSR.Toolkit
