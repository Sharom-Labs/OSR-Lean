module

public import OSR.Toolkit.SquareRootCalc

@[expose] public section

/-! # Reciprocal substitutions, square roots of powers, and integer multiples in exponentials

`InverseAndHalfIntegerPowerLaws` has the laws of the powers that the rules with the substitution `x → 1/x` need, and
those that read a half-integer power as a square root times an integer power. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Powers of `u⁻¹`, half-integer powers, and `e^(k u)`. -/
structure InverseAndHalfIntegerPowerLaws (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop where
  inv : ∀ u p, P.powDefined u p → P.powDefined u⁻¹ (-p) ∧ P.pow u⁻¹ (-p) = P.pow u p
  /-- A power with an exponent that is not an integer is defined only off the cut. -/
  any : ∀ u m p : 𝕜, (∀ k : ℤ, ¬m = k) → P.powDefined u m → P.powDefined u p
  /-- `u^(k + 1/2) = √u u^k`. -/
  half : ∀ u (k : ℤ), P.powDefined u (k + 2⁻¹) →
    I.rootDefined u 2 ∧ P.pow u (k + 2⁻¹) = I.root u 2 * u ^ k
  exp_int : ∀ (k : ℤ) u, I.exp (k * u) = I.exp u ^ k

theorem false_of_odd_eq_even {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (k n : ℤ) : (k : 𝕜) + 2⁻¹ ≠ n := fun h => by
  have h1 : ((2 * k + 1 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    linear_combination 2 * h
  have := Int.cast_injective h1
  omega

theorem InverseAndHalfIntegerPowerLaws.real (E : HeadInterpretation ℝ) : InverseAndHalfIntegerPowerLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  inv u p h := by
    rcases h with h | ⟨h0, k, rfl⟩
    · refine ⟨.inl (inv_pos.2 h), ?_⟩
      change u⁻¹ ^ (-p) = u ^ p
      rw [Real.inv_rpow h.le, Real.rpow_neg h.le, inv_inv]
    · refine ⟨.inr ⟨inv_ne_zero h0, -k, by push_cast; rfl⟩, ?_⟩
      change u⁻¹ ^ (-(k : ℝ)) = u ^ (k : ℝ)
      rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, zpow_neg, inv_inv]
  any _ _ _ hm h := .inl (h.resolve_right fun h => h.2.elim hm)
  half u k h := by
    rcases h with h | ⟨-, n, hn⟩
    · refine ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), le_of_lt h⟩, ?_⟩
      change u ^ ((k : ℝ) + 2⁻¹) = √u * u ^ k
      rw [Real.rpow_add h, Real.rpow_intCast, Real.sqrt_eq_rpow, mul_comm, one_div]
    · exact absurd hn (false_of_odd_eq_even k n)
  exp_int k u := by
    change Real.exp _ = Real.exp _ ^ k
    rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

theorem inv_mem_slitPlane {u : ℂ} (h : u ∈ Complex.slitPlane) : u⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg] at h ⊢
  refine ⟨?_, inv_ne_zero h.2⟩
  rw [Complex.arg_inv, ite_eq_right h.1]
  intro h1
  linarith [Complex.neg_pi_lt_arg u]

theorem InverseAndHalfIntegerPowerLaws.complex (E : HeadInterpretation ℂ) :
    InverseAndHalfIntegerPowerLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  inv u p h := by
    rcases h with h | ⟨h0, k, rfl⟩
    · refine ⟨.inl (inv_mem_slitPlane h), ?_⟩
      change u⁻¹ ^ (-p) = u ^ p
      rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 h).1, Complex.cpow_neg, inv_inv]
    · refine ⟨.inr ⟨inv_ne_zero h0, -k, by push_cast; rfl⟩, ?_⟩
      change u⁻¹ ^ (-(k : ℂ)) = u ^ (k : ℂ)
      rw [← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast, inv_zpow, zpow_neg, inv_inv]
  any _ _ _ hm h := .inl (h.resolve_right fun h => h.2.elim hm)
  half u k h := by
    rcases h with h | ⟨-, n, hn⟩
    · refine ⟨⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩, ?_⟩
      change u ^ ((k : ℂ) + 2⁻¹) = ComplexFunctions.sqrt u * u ^ k
      rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero h), Complex.cpow_intCast, ComplexFunctions.sqrt,
        mul_comm]
    · exact absurd hn (false_of_odd_eq_even k n)
  exp_int k u := Complex.exp_int_mul u k

/-- What holds at `a + b x` for `x` near `t` holds near `a + b t`. -/
theorem nhds_affine {a b t : 𝕜} (hb : b ≠ 0) {Q : 𝕜 → Prop} (h : ∀ᶠ x in 𝓝 t, Q (a + b * x)) :
    ∀ᶠ u in 𝓝 (a + b * t), Q u := by
  have hc : Tendsto (fun u => (u - a) * b⁻¹) (𝓝 (a + b * t)) (𝓝 t) := by
    have : ContinuousAt (fun u : 𝕜 => (u - a) * b⁻¹) (a + b * t) := by fun_prop
    simpa [ContinuousAt, hb, mul_comm b t] using this
  refine (hc.eventually h).mono fun u hu => ?_
  rwa [show a + b * ((u - a) * b⁻¹) = u by field_simp; ring] at hu

/-- What holds at `x` near `t ≠ 0` holds at `u⁻¹` for `u` near `t⁻¹`. -/
theorem nhds_inv {t : 𝕜} (h0 : t ≠ 0) {Q : 𝕜 → Prop} (h : ∀ᶠ x in 𝓝 t, Q x) :
    ∀ᶠ u in 𝓝 t⁻¹, Q u⁻¹ := by
  have hc := tendsto_inv₀ (inv_ne_zero h0)
  rw [inv_inv] at hc
  exact hc.eventually h

/-- A positive number is not `0`. -/
theorem SquareRootLaws.ne_of_pos (Q : SquareRootLaws I) {u : 𝕜} (h : I.lt 0 u) : u ≠ 0 := by
  obtain ⟨h1, h2⟩ := Q.pos u h
  rw [← Q.sq u h1]
  exact pow_ne_zero 2 h2

/-- What `E` gives for a list of heads, it gives for each one. -/
theorem _root_.OSR.HeadInterpretation.Admits.of_single_head {F : Type} {E : HeadInterpretation F} {sel : HeadSemantics → Option (HeadMeaning F)}
    {hs : List HeadSemantics} (h : E.Admits sel hs) {s : HeadSemantics} (hm : s ∈ hs) : E.Admits sel [s] :=
  fun _ hk => List.mem_singleton.1 hk ▸ h s hm

end OSR.Toolkit
