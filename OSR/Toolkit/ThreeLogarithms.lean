module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # `arccosh(1/(c x))/(d + e x)` and `arcsinh(1/(c x))/(d + e x)`

With `z = 1/(c x)` let `w = exp(-arccosh z)`, so `1 + w² = 2 z w`, or `w = exp(arcsinh z)`, so `1 - w² = -2 z w`. With `σ = 1` or
`σ = -1` and `R² = e² - σ c² d²`, the product `(1 + σ (e - R) w/(c d)) (1 + σ (e + R) w/(c d))` is `2 σ w (e + c d z)/(c d)`. So the
sum of the two logarithms minus `ln(1 + σ w²)` has the derivative `e/(d + e x)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- The derivative of the three logarithms. -/
theorem IsLogarithmOn.hasDerivAt_three_logarithms [CharZero 𝕜] {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) {w : 𝕜 → 𝕜} {l t c d e R z σ : 𝕜}
    (hw : HasLogarithmicDerivativeAt w l t) (h1 : S (1 + σ * (e + -1 * R) * w t * (c * d)⁻¹)) (h2 : S (1 + σ * (e + R) * w t * (c * d)⁻¹))
    (h3 : S (1 + σ * w t ^ 2)) (hσ : σ ^ 2 = 1) (hz : 1 + σ * w t ^ 2 = 2 * σ * z * w t) (hR : R ^ 2 = e ^ 2 + -σ * (c * d) ^ 2)
    (hcd : c * d ≠ 0) :
    HasDerivAt (fun v => g (1 + σ * (e + -1 * R) * w v * (c * d)⁻¹) + g (1 + σ * (e + R) * w v * (c * d)⁻¹) +
      -1 * g (1 + σ * w v ^ 2)) (l * (e * (z - w t) * (z * (e + c * d * z))⁻¹)) t := by
  have n1 := G.ne _ h1
  have n2 := G.ne _ h2
  have n3 := G.ne _ h3
  have n4 : 2 * σ * z * w t ≠ 0 := hz ▸ n3
  have w0 := hw.1
  have z0 : z ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul n4)
  have s0 : σ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul n4))
  have g1 := G.comp (((hw.2.const_mul (σ * (e + -1 * R))).mul_const (c * d)⁻¹).const_add 1) h1
  have g2 := G.comp (((hw.2.const_mul (σ * (e + R))).mul_const (c * d)⁻¹).const_add 1) h2
  have g3 := G.comp (((hw.2.fun_pow 2).const_mul σ).const_add 1) h3
  refine ((g1.fun_add g2).fun_add (g3.const_mul (-1))).congr_deriv ?_
  clear g1 g2 g3 hw h1 h2 h3
  rw [hz] at n3 ⊢
  generalize w t = y at *
  generalize c * d = k at *
  have hp : (1 + σ * (e + -1 * R) * y * k⁻¹) * (1 + σ * (e + R) * y * k⁻¹) = 2 * σ * y * (e + k * z) * k⁻¹ := by
    field_simp
    linear_combination k ^ 2 * hz - σ ^ 2 * y ^ 2 * hR + σ * k ^ 2 * y ^ 2 * hσ
  have z1 : e + k * z ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (hp ▸ mul_ne_zero n1 n2))
  have e1 : (1 + σ * (e + -1 * R) * y * k⁻¹)⁻¹ * (σ * (e + -1 * R) * (y * l) * k⁻¹) +
      (1 + σ * (e + R) * y * k⁻¹)⁻¹ * (σ * (e + R) * (y * l) * k⁻¹) = l * (e + k * y) * (e + k * z)⁻¹ := by
    have aux : ∀ p q : 𝕜, p ≠ 0 → q ≠ 0 → p⁻¹ = q * (p * q)⁻¹ := fun p q hp hq => by field_simp
    have e2 := aux _ _ n1 n2
    have e3 := aux _ _ n2 n1
    rw [mul_comm (1 + σ * (e + R) * y * k⁻¹), hp] at e3
    rw [hp] at e2
    rw [e2, e3]
    clear e2 e3 hp n1 n2
    field_simp
    linear_combination l * (-2 * σ * y * hR + 2 * k ^ 2 * y * hσ)
  rw [e1]
  push_cast
  field_simp
  ring

/-- `exp(2 z) = exp(z)²`. -/
theorem ExponentialOfInverseHyperbolicLaws.exp_two_mul (X : ExponentialOfInverseHyperbolicLaws I) (z : 𝕜) : I.exp (2 * z) = I.exp z ^ 2 := by simpa using X.int 2 z

/-- `w = exp(-arccosh(1/(c x)))`: its slope, `1 + w² = 2 w/(c x)`, and `1/(c x) - w = √(1 - c x) √(1 + c x)/(c x)`. -/
theorem _root_.OSR.FractionalPower.ArccoshDerivativeLaws.exp_neg_arcsech_logarithmic_derivative_and_relations (hc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (R : ReciprocalRoots I)
    (S : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) (A : TrigAndExpLaws I) {c t : 𝕜}
    (hN : ∀ᶠ v in 𝓝 t, c * v ≠ 0 ∧ I.fnDefined .arccosh (c * v)⁻¹) :
    HasLogarithmicDerivativeAt (fun v => (I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹) (t * (I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2))⁻¹ t ∧
      1 + 1 * (I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹ ^ 2 = 2 * 1 * (c * t)⁻¹ * (I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹ ∧
      (c * t)⁻¹ - (I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹ = I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2 * (c * t)⁻¹ := by
  obtain ⟨h, hW, -, -⟩ := hc.hasDerivAt_arccosh_reciprocal_const_mul ic R S hN
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have s1 : HasLogarithmicDerivativeAt (fun v => I.exp (I.fn .arccosh (c * v)⁻¹)) (-(t * (I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2))⁻¹) t :=
    ⟨X.ne _, (A.exp _).comp t hW⟩
  have hE := X.exp_arccosh_inv h u0 hf
  have hs : (I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2) ^ 2 = 1 + -(c * t) ^ 2 := by
    rw [← h.root_sq]
    exact ic.root_sq _ h.sq.1
  have E0 := X.ne (I.fn .arccosh (c * t)⁻¹)
  have hp : ((c * t)⁻¹ - I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2 * (c * t)⁻¹) * I.exp (I.fn .arccosh (c * t)⁻¹) = 1 := by
    rw [hE]
    generalize I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2 = s at *
    have k := mul_inv_cancel₀ u0
    generalize (c * t)⁻¹ = i at *
    linear_combination -i ^ 2 * hs + (c * t * i + 1) * k
  have hw : (I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹ = (c * t)⁻¹ - I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2 * (c * t)⁻¹ :=
    inv_eq_of_mul_eq_one_left hp
  refine ⟨s1.inv.congr_logarithmic_derivative (neg_neg _), ?_, by rw [hw]; ring⟩
  rw [hw]
  generalize I.root (1 + -(c * t)) 2 * I.root (1 + c * t) 2 = s at *
  have k := mul_inv_cancel₀ u0
  generalize (c * t)⁻¹ = i at *
  linear_combination i ^ 2 * hs - (c * t * i + 1) * k

/-- `w = exp(arcsinh(1/(c x)))`: its slope, `1 - w² = -2 w/(c x)`, and `1/(c x) - w = -√(1 + 1/(c x)²)`. -/
theorem _root_.OSR.FractionalPower.InverseFunctionDerivativeLaws.exp_arccsch_logarithmic_derivative_and_relations (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) (A : TrigAndExpLaws I) {c t : 𝕜}
    (u0 : c * t ≠ 0) (hf : I.fnDefined .arcsinh (c * t)⁻¹) :
    SquareRootDefinedAndNonzero I (1 + (c * t)⁻¹ ^ 2) ∧
      HasDerivAt (fun v => I.fn .arcsinh (c * v)⁻¹) (-(c * (t ^ 2 * I.root (1 + (c * t)⁻¹ ^ 2) 2))⁻¹) t ∧
      HasLogarithmicDerivativeAt (fun v => I.exp (I.fn .arcsinh (c * v)⁻¹)) (-(c * (t ^ 2 * I.root (1 + (c * t)⁻¹ ^ 2) 2))⁻¹) t ∧
      1 + -1 * I.exp (I.fn .arcsinh (c * t)⁻¹) ^ 2 = 2 * -1 * (c * t)⁻¹ * I.exp (I.fn .arcsinh (c * t)⁻¹) ∧
      (c * t)⁻¹ - I.exp (I.fn .arcsinh (c * t)⁻¹) = -I.root (1 + (c * t)⁻¹ ^ 2) 2 := by
  have hk := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hk.1 hk.2
  have hs := ic.root_sq _ hk.1
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have hW : HasDerivAt (fun v => I.fn .arcsinh (c * v)⁻¹) (-(c * (t ^ 2 * I.root (1 + (c * t)⁻¹ ^ 2) 2))⁻¹) t :=
    ((ic.arcsinh _ hf).comp t (hu.fun_inv u0)).congr_deriv (by
      generalize I.root _ 2 = s at *
      field_simp)
  have hE := X.arcsinh _ hf
  refine ⟨hk, hW, ⟨X.ne _, (A.exp _).comp t hW⟩, ?_, by rw [hE]; ring⟩
  rw [hE]
  linear_combination -hs

/-- The derivative of `(a + b arccosh(1/(c x))) Λ/e` for the three logarithms `Λ`, and the values in the integrals. -/
theorem IsLogarithmOn.hasDerivAt_linear_arcsech_mul_three_logarithms [CharZero 𝕜] {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) (hc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I)
    (R : ReciprocalRoots I) (C : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) (A : TrigAndExpLaws I) {a b c d e r t : 𝕜}
    (hN : ∀ᶠ v in 𝓝 t, c * v ≠ 0 ∧ I.fnDefined .arccosh (c * v)⁻¹) (hy : d + e * t ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (hr : r ^ 2 = -1 * c ^ 2 * d ^ 2 + e ^ 2)
    (h1 : S (1 + (e + -1 * r) * (c * d * I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹))
    (h2 : S (1 + (e + r) * (c * d * I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹))
    (h3 : S (1 + 1 * (I.exp (2 * I.fn .arccosh (c * t)⁻¹))⁻¹)) :
    SquareRootDefinedAndNonzero I ((1 + -1 * c * t) * (1 + c * t)⁻¹) ∧ t * (1 + -1 * c * t) ≠ 0 ∧ 1 + c * t ≠ 0 ∧
      HasDerivAt (fun v => (a + b * I.fn .arccosh (c * v)⁻¹) *
        (g (1 + (e + -1 * r) * (c * d * I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹) +
          g (1 + (e + r) * (c * d * I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹) +
          -1 * g (1 + 1 * (I.exp (2 * I.fn .arccosh (c * v)⁻¹))⁻¹)) * e⁻¹)
        ((a + b * I.fn .arccosh (c * t)⁻¹) * (d + e * t)⁻¹ +
          -(b * e⁻¹ * (I.root ((1 + -1 * c * t) * (1 + c * t)⁻¹) 2 * (t * (1 + -1 * c * t))⁻¹) *
            (g (1 + (e + -1 * r) * (c * d * I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹) +
              g (1 + (e + r) * (c * d * I.exp (I.fn .arccosh (c * t)⁻¹))⁻¹) +
              -1 * g (1 + 1 * (I.exp (2 * I.fn .arccosh (c * t)⁻¹))⁻¹)))) t := by
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨h, hW, -, -⟩ := hc.hasDerivAt_arccosh_reciprocal_const_mul ic R C hN
  obtain ⟨sw, w1, w2⟩ := hc.exp_neg_arcsech_logarithmic_derivative_and_relations ic R C X A hN
  have f1 : ∀ y v, 1 + y * (c * d * I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹ =
      1 + 1 * y * (I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹ * (c * d)⁻¹ := fun y v => by
    rw [mul_inv (c * d)]
    ring
  have f2 : ∀ v, 1 + 1 * (I.exp (2 * I.fn .arccosh (c * v)⁻¹))⁻¹ = 1 + 1 * (I.exp (I.fn .arccosh (c * v)⁻¹))⁻¹ ^ 2 := fun v => by
    rw [X.exp_two_mul, inv_pow]
  simp only [f1, f2] at h1 h2 h3 ⊢
  have H := ((hW.const_mul b).const_add a).fun_mul
    (G.hasDerivAt_three_logarithms sw h1 h2 h3 (one_pow 2) w1 (by rw [hr]; ring) (mul_ne_zero c0 d0)) |>.mul_const e⁻¹
  have e1 : 1 + -1 * c * t = 1 + -(c * t) := by ring
  obtain ⟨k1, k2⟩ := X.ratio _ h.minus h.plus
  have p0 := h.prod_ne
  have q1 := ic.root_sq _ h.minus.1
  have m0 := h.minus.2
  rw [e1]
  refine ⟨k1, mul_ne_zero t0 m0, h.plus.2, H.congr_deriv ?_⟩
  clear H hW sw f1 f2
  beta_reduce
  rw [w2, k2]
  have r1 := left_ne_zero_of_mul p0
  have r2 := right_ne_zero_of_mul p0
  generalize g _ + g _ + -1 * g _ = Λ
  generalize I.fn .arccosh (c * t)⁻¹ = θ
  generalize I.root (1 + -(c * t)) 2 = s at *
  generalize I.root (1 + c * t) 2 = q at *
  rw [← q1]
  have k : e + c * d * (c * t)⁻¹ = (d + e * t) * t⁻¹ := by
    field_simp
    ring
  rw [k]
  field_simp
  ring

/-- The derivative of `(a + b arcsinh(1/(c x))) Λ/e` for the three logarithms `Λ`, and the values in the integrals. -/
theorem IsLogarithmOn.hasDerivAt_linear_arccsch_mul_three_logarithms [CharZero 𝕜] {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) (ic : InverseFunctionDerivativeLaws I)
    (X : ExponentialOfInverseHyperbolicLaws I) (A : TrigAndExpLaws I) {a b c d e r t : 𝕜}
    (u0 : c * t ≠ 0) (hf : I.fnDefined .arcsinh (c * t)⁻¹) (hy : d + e * t ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (hr : r ^ 2 = c ^ 2 * d ^ 2 + e ^ 2)
    (h1 : S (1 + -1 * (e + -1 * r) * I.exp (I.fn .arcsinh (c * t)⁻¹) * (c * d)⁻¹))
    (h2 : S (1 + -1 * (e + r) * I.exp (I.fn .arcsinh (c * t)⁻¹) * (c * d)⁻¹))
    (h3 : S (1 + -1 * I.exp (2 * I.fn .arcsinh (c * t)⁻¹))) :
    SquareRootDefinedAndNonzero I (1 + 1 * (c ^ 2 * t ^ 2)⁻¹) ∧ t ^ 2 * I.root (1 + 1 * (c ^ 2 * t ^ 2)⁻¹) 2 ≠ 0 ∧
      HasDerivAt (fun v => (a + b * I.fn .arcsinh (c * v)⁻¹) *
        (g (1 + -1 * (e + -1 * r) * I.exp (I.fn .arcsinh (c * v)⁻¹) * (c * d)⁻¹) +
          g (1 + -1 * (e + r) * I.exp (I.fn .arcsinh (c * v)⁻¹) * (c * d)⁻¹) +
          -1 * g (1 + -1 * I.exp (2 * I.fn .arcsinh (c * v)⁻¹))) * e⁻¹)
        ((a + b * I.fn .arcsinh (c * t)⁻¹) * (d + e * t)⁻¹ +
          -(b * (c * e)⁻¹ * (t ^ 2 * I.root (1 + 1 * (c ^ 2 * t ^ 2)⁻¹) 2)⁻¹ *
            (g (1 + -1 * (e + -1 * r) * I.exp (I.fn .arcsinh (c * t)⁻¹) * (c * d)⁻¹) +
              g (1 + -1 * (e + r) * I.exp (I.fn .arcsinh (c * t)⁻¹) * (c * d)⁻¹) +
              -1 * g (1 + -1 * I.exp (2 * I.fn .arcsinh (c * t)⁻¹))))) t := by
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨hk, hW, sw, w1, w2⟩ := ic.exp_arccsch_logarithmic_derivative_and_relations X A u0 hf
  have r0 := ic.root_ne_zero hk.1 hk.2
  simp only [X.exp_two_mul] at h3 ⊢
  have H := ((hW.const_mul b).const_add a).fun_mul
    (G.hasDerivAt_three_logarithms sw h1 h2 h3 (by ring) w1 (by rw [hr]; ring) (mul_ne_zero c0 d0)) |>.mul_const e⁻¹
  have e1 : 1 + 1 * (c ^ 2 * t ^ 2)⁻¹ = 1 + (c * t)⁻¹ ^ 2 := by rw [inv_pow, mul_pow]; ring
  rw [e1]
  refine ⟨hk, mul_ne_zero (pow_ne_zero 2 t0) r0, H.congr_deriv ?_⟩
  clear H hW sw
  beta_reduce
  rw [w2]
  generalize g _ + g _ + -1 * g _ = Λ
  generalize I.fn .arcsinh (c * t)⁻¹ = θ
  generalize I.root (1 + (c * t)⁻¹ ^ 2) 2 = s at *
  have k : e + c * d * (c * t)⁻¹ = (d + e * t) * t⁻¹ := by
    field_simp
    ring
  rw [k]
  field_simp
  ring

/-- The arguments of the three logarithms are not 0. -/
theorem three_logarithm_arguments_ne_zero [CharZero 𝕜] {w c d e R z σ : 𝕜} (w0 : w ≠ 0) (hσ : σ ^ 2 = 1) (hz : 1 + σ * w ^ 2 = 2 * σ * z * w)
    (hR : R ^ 2 = e ^ 2 + -σ * (c * d) ^ 2) (hcd : c * d ≠ 0) (z0 : z ≠ 0) (z1 : e + c * d * z ≠ 0) :
    1 + σ * (e + -1 * R) * w * (c * d)⁻¹ ≠ 0 ∧ 1 + σ * (e + R) * w * (c * d)⁻¹ ≠ 0 ∧ 1 + σ * w ^ 2 ≠ 0 := by
  have s0 : σ ≠ 0 := fun h => by simp [h] at hσ
  generalize c * d = k at *
  have hp : (1 + σ * (e + -1 * R) * w * k⁻¹) * (1 + σ * (e + R) * w * k⁻¹) = 2 * σ * w * (e + k * z) * k⁻¹ := by
    field_simp
    linear_combination k ^ 2 * hz - σ ^ 2 * w ^ 2 * hR + σ * k ^ 2 * w ^ 2 * hσ
  have h := hp ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) w0) z1) (inv_ne_zero hcd)
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, hz ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) z0) w0⟩

/-- `e - R` and `e + R` are not 0. -/
theorem sub_root_ne_zero_and_add_root_ne_zero {k e R s : 𝕜} (hk : k ≠ 0) (hs : s ≠ 0) (hR : R ^ 2 = e ^ 2 + s * k ^ 2) : e + -1 * R ≠ 0 ∧ e + R ≠ 0 := by
  have h : (e + -1 * R) * (e + R) ≠ 0 := by
    rw [show (e + -1 * R) * (e + R) = -(s * k ^ 2) by linear_combination -hR]
    exact neg_ne_zero.2 (mul_ne_zero hs (pow_ne_zero 2 hk))
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-- `1 + y w` and `1 + σ w²` vary with `w`. -/
theorem HasLogarithmicDerivativeAt.exists_hasDerivAt_one_add_const_mul_ne_zero {w : 𝕜 → 𝕜} {l t y : 𝕜} (hw : HasLogarithmicDerivativeAt w l t) (l0 : l ≠ 0) (y0 : y ≠ 0) :
    ∃ f', HasDerivAt (fun v => 1 + y * w v) f' t ∧ f' ≠ 0 :=
  ⟨_, (hw.2.const_mul y).const_add 1, mul_ne_zero y0 (mul_ne_zero hw.1 l0)⟩

theorem HasLogarithmicDerivativeAt.exists_hasDerivAt_one_add_const_mul_sq_ne_zero [CharZero 𝕜] {w : 𝕜 → 𝕜} {l t σ : 𝕜} (hw : HasLogarithmicDerivativeAt w l t) (l0 : l ≠ 0) (s0 : σ ≠ 0) :
    ∃ f', HasDerivAt (fun v => 1 + σ * w v ^ 2) f' t ∧ f' ≠ 0 :=
  ⟨_, ((hw.2.fun_pow 2).const_mul σ).const_add 1, by
    have := hw.1
    simp [this, l0, s0]⟩

end OSR.Toolkit
