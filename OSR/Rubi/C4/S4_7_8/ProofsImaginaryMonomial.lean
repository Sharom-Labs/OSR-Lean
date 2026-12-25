module

public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.C4.S4_7_8.StatedImaginaryMonomial
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ElementaryDerivatives
public import OSR.Toolkit.ImaginaryLogarithmFactor
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.8: a sine or cosine of `a + b ln(c x^n)` as two powers of `x` -/

namespace OSR.Rubi.S4_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule25_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25_offCut.conditions rule25_offCut.body rule25_offCut.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule25_offCut, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule25_offCut, DefinedF, evalF] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule25_offCut_v2fractional_complex : CRule.HoldsFX rule25_offCut.heads rule25_offCut .complex := by
  refine ⟨by simp [Supported, rule25_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule25_offCut_cut E, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule25_offCut.conditions (cutAway rule25_offCut.body rule25_offCut.offCutComplex)
    rule25_offCut.result rule25_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule25_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := hasDerivAt_const t (1 : ℂ)
  have k1 := hasDerivAt_monomial_quotient E (R := fun _ => (1 : ℂ)) (k := -(Complex.I * b * d)) (r := 0)
    (s := -(Complex.I * b * d * n)) hR (by simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient E (R := fun _ => (1 : ℂ)) (k := Complex.I * b * d) (r := 0)
    (s := Complex.I * b * d * n) hR (by simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (Complex.I * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (-Complex.I * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (-(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (Complex.I * b * d * n)).self_of_nhds
  linear_combination (Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (-Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (-Complex.I) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2 -
    1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * Complex.sin (d * (a + b * Complex.log (c * t ^ n))) * Complex.I_sq

theorem rule26_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule26_offCut.conditions rule26_offCut.body rule26_offCut.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule26_offCut, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule26_offCut, DefinedF, evalF] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule26_offCut_v2fractional_complex : CRule.HoldsFX rule26_offCut.heads rule26_offCut .complex := by
  refine ⟨by simp [Supported, rule26_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule26_offCut_cut E, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule26_offCut.conditions (cutAway rule26_offCut.body rule26_offCut.offCutComplex)
    rule26_offCut.result rule26_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule26_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := hasDerivAt_const t (1 : ℂ)
  have k1 := hasDerivAt_monomial_quotient E (R := fun _ => (1 : ℂ)) (k := -(Complex.I * b * d)) (r := 0)
    (s := -(Complex.I * b * d * n)) hR (by simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient E (R := fun _ => (1 : ℂ)) (k := Complex.I * b * d) (r := 0)
    (s := Complex.I * b * d * n) hR (by simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (1 * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (1 * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (-(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (Complex.I * b * d * n)).self_of_nhds
  linear_combination (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (1) / 2 * 1 * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2

theorem rule27_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule27_offCut.conditions rule27_offCut.body rule27_offCut.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule27_offCut, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule27_offCut, DefinedF, evalF] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule27_offCut_v2fractional_complex : CRule.HoldsFX rule27_offCut.heads rule27_offCut .complex := by
  refine ⟨by simp [Supported, rule27_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule27_offCut_cut E, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule27_offCut.conditions (cutAway rule27_offCut.body rule27_offCut.offCutComplex)
    rule27_offCut.result rule27_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule27_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q, env "i" = i, env "r" = r at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨hr, ⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := K.hasDerivAt_scale hr.self_of_nhds
  have k1 := hasDerivAt_monomial_quotient E (R := fun v => (i * v) ^ r) (k := -(Complex.I * b * d)) (r := r)
    (s := r + -(Complex.I * b * d * n)) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient E (R := fun v => (i * v) ^ r) (k := Complex.I * b * d) (r := r)
    (s := r + Complex.I * b * d * n) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (Complex.I * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (-Complex.I * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (r + -(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (r + Complex.I * b * d * n)).self_of_nhds
  linear_combination (Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (-Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (-Complex.I) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2 -
    ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * Complex.sin (d * (a + b * Complex.log (c * t ^ n))) * Complex.I_sq

theorem rule28_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule28_offCut.conditions rule28_offCut.body rule28_offCut.offCutComplex := by
  refine cutThin_cons (cutThin_of_moves (by decide)) (cutThin_of_varies fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  simp [rule28_offCut, CondF, DefinedF, evalF] at hcs
  have h : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n") ∧
      env "c" * (PowerExt.complexWith E).pow v (env "n") ≠ 0 := hF.mono fun v hv => by
    have := ((definedF_cutAway_complex _ _).1 hv).1
    simp [rule28_offCut, DefinedF, evalF] at this
    exact ⟨this.2.1, this.2.2⟩
  refine ⟨h.mono fun v hv => by simpa [DefinedF, evalF] using hv.1,
    Varies.congr (f := fun v => env "c" * (PowerExt.complexWith E).pow v (env "n"))
      ⟨_, nhdsWithin_le_nhds <| h.mono fun v hv => ⟨(K.hasDerivAt_var hv.1).const_mul (env "c"), ?_⟩⟩
      fun v => by simp [evalF]⟩
  exact mul_ne_zero (left_ne_zero_of_mul hv.2)
    (div_ne_zero (mul_ne_zero hcs (A.ne_zero _ _ hv.1)) (K.ne_zero _ _ hv.1))

/-- Off the branch cuts of `c x^n` and `x`, over ℂ. -/
theorem rule28_offCut_v2fractional_complex : CRule.HoldsFX rule28_offCut.heads rule28_offCut .complex := by
  refine ⟨by simp [Supported, rule28_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule28_offCut_cut E, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule28_offCut.conditions (cutAway rule28_offCut.body rule28_offCut.offCutComplex)
    rule28_offCut.result rule28_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule28_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h,
    env "m" = m, env "n" = n, env "q" = q, env "i" = i, env "r" = r at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl,
    show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hx : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v q := fun q => (show ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane from hC.2).mono fun _ h => .inl h
  have hu : ∀ q, ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined (c * v ^ n) q := fun q => hC.1.2.mono fun _ h => .inl h
  have h0 : ∀ q : ℂ, ∀ᶠ v in 𝓝 t, ¬v ^ q = 0 := fun q => (hx q).mono fun v h => A.ne_zero _ _ h
  obtain ⟨⟨hr, ⟨hm, hg⟩, hh⟩, hn, hl⟩ := hF
  refine ⟨by repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩,
    fun Φ H1 H2 => ⟨by
      repeat' first | assumption | exact hx _ | exact hu _ | exact (h0 _).mono fun _ h => .inl h | refine ⟨?_, ?_⟩, ?_⟩⟩
  have ht := mem_of_mem_nhds hC.2
  have hu0 := hC.1.2.self_of_nhds
  have t0 := Complex.slitPlane_ne_zero ht
  have hR := K.hasDerivAt_scale hr.self_of_nhds
  have k1 := hasDerivAt_monomial_quotient E (R := fun v => (i * v) ^ r) (k := -(Complex.I * b * d)) (r := r)
    (s := r + -(Complex.I * b * d * n)) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  have k2 := hasDerivAt_monomial_quotient E (R := fun v => (i * v) ^ r) (k := Complex.I * b * d) (r := r)
    (s := r + Complex.I * b * d * n) hR (by
      have hi := left_ne_zero_of_mul (K.ne_zero _ _ hr.self_of_nhds)
      change r * i * (i * t) ^ r / (i * t) = _
      field_simp) ht hu0 (by ring)
  obtain ⟨e1, e2⟩ := exp_mul_cpow_imaginary E a b d hu0
  refine ((((k1.const_mul (1 * Complex.exp (-(Complex.I * a * d)) * 2⁻¹)).fun_mul H1).fun_add
    ((k2.const_mul (1 * Complex.exp (Complex.I * a * d) * 2⁻¹)).fun_mul H2)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by dsimp only; ring)
  have z1 := mul_inv_cancel₀ (h0 (r + -(Complex.I * b * d * n))).self_of_nhds
  have z2 := mul_inv_cancel₀ (h0 (r + Complex.I * b * d * n)).self_of_nhds
  linear_combination (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e1 + (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * e2 +
    (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (-(Complex.I * a * d)) * (c * t ^ n) ^ (-(Complex.I * b * d))) * z1 +
    (1) / 2 * ((i * t) ^ r) * ((h * (e + f * Complex.log (g * t ^ m))) ^ q) * (Complex.exp (Complex.I * a * d) * (c * t ^ n) ^ (Complex.I * b * d)) * z2

end OSR.Rubi.S4_7_8
