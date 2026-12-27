module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionOpenMap
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `f((a + b x)^(1/n))`, `f(((a + b x)/(c + d x))^(1/n))`, and `f((c x)^k)/x` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The powers of `y = u^(1/n)` for an integer `n`. -/
theorem Section09_03.pow_inv_int_exponent_identities (L : InterpretationLaws I P) {u n : 𝕜} (hn : ∃ k : ℤ, n = k) (n0 : n ≠ 0) (h : P.powDefined u n⁻¹) :
    P.pow u n⁻¹ ≠ 0 ∧ P.powDefined (P.pow u n⁻¹) (n + -1 * 1) ∧ P.powDefined (P.pow u n⁻¹) n ∧
      P.pow (P.pow u n⁻¹) n = u ∧ P.pow (P.pow u n⁻¹) (n + -1 * 1) * P.pow u n⁻¹ = u ∧
      P.pow u (n⁻¹ + -1) = P.pow u n⁻¹ * u⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  have y0 := L.alg.ne_zero _ _ h
  have u0 := L.pow.ne_zero _ _ h
  have e : P.pow u (k : 𝕜)⁻¹ ^ k = u := by
    rw [← (L.alg.mul_int _ _ k h).2, inv_mul_cancel₀ n0, L.pow.pow_one]
  have e1 : (k : 𝕜) + -1 * 1 = ((k - 1 : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨y0, e1 ▸ L.pow.int_defined _ _ y0, L.pow.int_defined _ _ y0, by rw [L.pow.pow_int, e], ?_, ?_⟩
  · rw [e1, L.pow.pow_int, ← zpow_add_one₀ y0, sub_add_cancel, e]
  · have := L.pow.pow_add_int u (k : 𝕜)⁻¹ (-1) u0
    simpa using this

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule038FunctionOfLinearPowerSubstitution.conditions rubi09_03Rule038FunctionOfLinearPowerSubstitution.body rubi09_03Rule038FunctionOfLinearPowerSubstitution.result rubi09_03Rule038FunctionOfLinearPowerSubstitution.integrals rubi09_03Rule038FunctionOfLinearPowerSubstitution.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  rw [rubi09_03Rule038FunctionOfLinearPowerSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul]
  obtain ⟨hn, -, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow (env "a" + env "b" * v) ((env "n")⁻¹ + -1) * env "b",
    env "n" * (env "b")⁻¹, fun _ => rfl, fun v ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  have n0 : env "n" ≠ 0 := by
    rcases h1 with ⟨k, hk, h⟩ | h
    · rw [toInt?_neg_one] at hk
      exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  obtain ⟨y0, d1, -, -, e2, e3⟩ := Section09_03.pow_inv_int_exponent_identities L hn n0 h2
  have u0 := L.pow.ne_zero _ _ h2
  have k : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  refine ⟨L.hasDerivAt_pow_comp k (.inr h2), ?_, ⟨n0, h2⟩, ⟨d1, h3⟩, ?_, fun z => ⟨b0, rfl⟩⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0))) b0
  · beta_reduce
    rw [e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    field_simp
    linear_combination -f0 * e2

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.integrals rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  rw [rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul, toInt?_neg_one]
  obtain ⟨hn, -, -, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) ((env "n")⁻¹ + -1) *
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹),
    env "n" * (env "b" * env "c" + -1 * (env "a" * env "d")), fun _ => rfl, fun v ⟨⟨h0, h1, h2⟩, h3⟩ => ?_⟩
  have ne : ∀ w : 𝕜, ((∃ n, some (-1 : ℤ) = some n ∧ (n < 0 → ¬w = 0)) ∨ P.powDefined w (-1)) → w ≠ 0 := by
    rintro w (⟨k, hk, h⟩ | h)
    · exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  have n0 := ne _ h1
  have w0 := ne _ h0
  obtain ⟨y0, d1, d2, e1, e2, e3⟩ := Section09_03.pow_inv_int_exponent_identities L hn n0 h2
  have u0 := L.pow.ne_zero _ _ h2
  have k1 : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  have k2 : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "d")).const_add (env "c")
  have k : HasDerivAt (fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹) v :=
    (k1.fun_mul (k2.fun_inv w0)).congr_deriv (by field_simp; ring)
  have q0 : env "b" + -1 * (env "d" * ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)) =
      (env "b" * env "c" + -1 * (env "a" * env "d")) * (env "c" + env "d" * v)⁻¹ := by
    field_simp
    ring
  have q1 := mul_ne_zero b0 (inv_ne_zero w0)
  refine ⟨L.hasDerivAt_pow_comp k (.inr h2), ?_, ⟨w0, n0, h2⟩, ⟨⟨d1, h3⟩, d2, ?_⟩, ?_, fun z => rfl⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0)))
      (mul_ne_zero b0 (inv_ne_zero (pow_ne_zero 2 w0)))
  · rw [e1, q0]
    exact pow_ne_zero 2 q1
  · beta_reduce
    rw [e1, q0, e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    generalize (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹ = q at *
    generalize env "b" * env "c" + -1 * (env "a" * env "d") = D at *
    field_simp
    linear_combination -f0 * e2

theorem rubi09_03Rule053FunctionOfXPowerOverXSubstitution_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule053FunctionOfXPowerOverXSubstitution.conditions rubi09_03Rule053FunctionOfXPowerOverXSubstitution.body rubi09_03Rule053FunctionOfXPowerOverXSubstitution.result rubi09_03Rule053FunctionOfXPowerOverXSubstitution.integrals rubi09_03Rule053FunctionOfXPowerOverXSubstitution.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  rw [rubi09_03Rule053FunctionOfXPowerOverXSubstitution] at hc ⊢
  read_powers at hc ⊢
  obtain ⟨c0, k0⟩ := hc
  refine ⟨_, fun v => env "k" * P.pow (env "c" * v) (env "k" + -1) * env "c", (env "k")⁻¹, fun _ => rfl,
    fun v ⟨⟨h1, h2⟩, v0⟩ => ?_⟩
  have y0 := L.alg.ne_zero _ _ h1
  have u0 := L.pow.ne_zero _ _ h1
  have k : HasDerivAt (fun v => env "c" * v) (env "c") v := by
    simpa using (hasDerivAt_id' v).const_mul (env "c")
  have e3 : P.pow (env "c" * v) (env "k" + -1) = P.pow (env "c" * v) (env "k") * (env "c" * v)⁻¹ := by
    simpa using L.pow.pow_add_int (env "c" * v) (env "k") (-1) u0
  refine ⟨L.hasDerivAt_pow_comp k (.inr h1), ?_, h1, ⟨h2, y0⟩, ?_, fun z => ⟨k0, by rw [one_mul]⟩⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero u0))) c0
  · beta_reduce
    rw [e3]
    field_simp

/-- The quotient of two square roots, where `C (d + e x) (f + g x) = e g D(x)`. -/
theorem Section09_03.exists_hasDerivAt_sqrt_linear_div_sqrt_linear [CharZero 𝕜] (L : InterpretationLaws I P) {d e f g v D C : 𝕜} (C0 : C ≠ 0) (h0 : e * f + -1 * d * g ≠ 0)
    (hD : C * ((d + e * v) * (f + g * v)) = e * g * D) (he : e * g ≠ 0) (D0 : D ≠ 0)
    (h1 : I.rootDefined (d + e * v) 2) (h2 : I.rootDefined (f + g * v) 2) :
    ∃ y', HasDerivAt (fun v => I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹) y' v ∧ y' ≠ 0 ∧
      I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹ ≠ 0 ∧
      D⁻¹ = 2 * e * g * (C * (e * f + -1 * d * g))⁻¹ * ((I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹)⁻¹ * y') := by
  have hp := mul_ne_zero he D0
  rw [← hD] at hp
  have u0 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have w0 := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have k1 : HasDerivAt (fun v => d + e * v) e v := by
    simpa using ((hasDerivAt_id' v).const_mul e).const_add d
  have k2 : HasDerivAt (fun v => f + g * v) g v := by
    simpa using ((hasDerivAt_id' v).const_mul g).const_add f
  have r1 := (L.hasDerivAt_root_comp k1 h1 u0).1
  have r2 := (L.hasDerivAt_root_comp k2 h2 w0).1
  have s1 := L.root_sq _ h1
  have s2 := L.root_sq _ h2
  generalize hR1 : I.root (d + e * v) 2 = R1 at *
  generalize hR2 : I.root (f + g * v) 2 = R2 at *
  have R10 : R1 ≠ 0 := by rintro rfl; exact u0 (by rw [← s1]; ring)
  have R20 : R2 ≠ 0 := by rintro rfl; exact w0 (by rw [← s2]; ring)
  refine ⟨_, (r1.fun_mul (r2.fun_inv (by rwa [hR2]))).congr_deriv
    (g' := 2⁻¹ * (R1 * R2⁻¹) * ((e * f + -1 * d * g) * ((d + e * v) * (f + g * v))⁻¹)) ?_, ?_, ?_, ?_⟩
  · have hq : e * f + -1 * d * g = e * (f + g * v) - g * (d + e * v) := by ring
    simp only [hR1, hR2, hq]
    generalize d + e * v = U at *
    generalize f + g * v = W at *
    field_simp
    ring
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero R10 (inv_ne_zero R20)))
      (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero u0 w0)))
  · exact mul_ne_zero R10 (inv_ne_zero R20)
  · generalize e * f + -1 * d * g = K at *
    generalize d + e * v = U at *
    generalize f + g * v = W at *
    field_simp
    linear_combination hD

theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.conditions rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.body rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.result rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.integrals rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  rw [rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one]
  obtain ⟨c1, c2, C0, h0⟩ := hc
  have he : env "e" * env "g" ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h | h <;> simp only [h, zero_mul, mul_zero, add_zero, zero_add] at c1 c2 h0 <;>
      simp_all
  refine ⟨_, fun v => deriv (fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) v,
    2 * env "e" * env "g" * (env "C" * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹, fun _ => rfl,
    fun v ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ => ?_⟩
  obtain ⟨y', k, y1, y0, e⟩ := Section09_03.exists_hasDerivAt_sqrt_linear_div_sqrt_linear L (D := env "A" + env "B" * v + env "C" * v ^ 2) C0 h0
    (by linear_combination c1 - v * c2) he h6 h1 h2
  beta_reduce
  rw [k.deriv]
  rw [show env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹ =
    env "c" * (I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) by ring] at h4 h5 ⊢
  refine ⟨k, y1, ⟨h1, h2, ?_⟩, ⟨⟨h4, h5⟩, y0⟩, ?_, fun z => ⟨mul_ne_zero C0 h0, rfl⟩⟩
  · exact fun h => y0 (by rw [h]; simp)
  · rw [e]
    ring

theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.conditions rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.body rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.result rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.integrals rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  rw [rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one]
  obtain ⟨c1, c2, C0, h0⟩ := hc
  have he : env "e" * env "g" ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h | h <;> simp only [h, zero_mul, mul_zero, add_zero, zero_add] at c1 c2 h0 <;>
      simp_all
  refine ⟨_, fun v => deriv (fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) v,
    2 * env "e" * env "g" * (env "C" * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹, fun _ => rfl,
    fun v ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ => ?_⟩
  obtain ⟨y', k, y1, y0, e⟩ := Section09_03.exists_hasDerivAt_sqrt_linear_div_sqrt_linear L (D := env "A" + env "C" * v ^ 2) C0 h0
    (by linear_combination c1 + v * env "C" * c2) he h6 h1 h2
  beta_reduce
  rw [k.deriv]
  rw [show env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹ =
    env "c" * (I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) by ring] at h4 h5 ⊢
  refine ⟨k, y1, ⟨h1, h2, ?_⟩, ⟨⟨h4, h5⟩, y0⟩, ?_, fun z => ⟨mul_ne_zero C0 h0, rfl⟩⟩
  · exact fun h => y0 (by rw [h]; simp)
  · rw [e]
    ring

theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.heads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.heads], fun E _ => rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.heads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.heads], fun E _ => rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.heads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.heads], fun E _ => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.heads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.heads], fun E _ => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitution.heads rubi09_03Rule038FunctionOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitution.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitution.heads rubi09_03Rule038FunctionOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitution.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_03Rule053FunctionOfXPowerOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule053FunctionOfXPowerOverXSubstitution.heads rubi09_03Rule053FunctionOfXPowerOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule053FunctionOfXPowerOverXSubstitution.heads], fun E _ => rubi09_03Rule053FunctionOfXPowerOverXSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule053FunctionOfXPowerOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule053FunctionOfXPowerOverXSubstitution.heads rubi09_03Rule053FunctionOfXPowerOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule053FunctionOfXPowerOverXSubstitution.heads], fun E _ => rubi09_03Rule053FunctionOfXPowerOverXSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitution.heads rubi09_03Rule067FunctionOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitution.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitution.heads rubi09_03Rule067FunctionOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitution.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitution_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
