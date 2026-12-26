module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import OSR.Decide
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `∫ x^m sinᵖ(a + b xⁿ)` integrated by parts twice, for integers `p ≥ 2`,
`n > 0`, `m < -2n + 1` and `m + n + 1 ≠ 0`. -/
theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hc : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hsc : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.body
      rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hgn := hcond (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hgm := hcond (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"))
    (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hne := hcond (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0))
    (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkp] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hplt : 1 < p := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((1 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_one]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hmlt : m < -2 * n + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm, hn] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) (((-2 * n + 1 : ℤ) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hmn1' : (m : 𝕜) + n + 1 ≠ 0 := by
    have := hne.2.2
    simpa [eval, hm, hn] using this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨(p - 2).toNat, by omega⟩
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n + 1) = some (m + n + 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((m : 𝕜) + 2 * n) = some (m + 2 * n) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 2 + -1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? ((k : 𝕜) + 2 - 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e6 : I.toInt? ((k : 𝕜) + 2 + -2) = some k := T _ _ (by push_cast; ring)
  have e7 : I.toInt? ((k : 𝕜) + 2 - 2) = some k := T _ _ (by push_cast; ring)
  have e8 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e9 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have e10 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := T _ _ (by push_cast; ring)
  have z2 : ∀ x : 𝕜, x ^ ((k : ℤ) + 2) = x ^ (k + 2) := fun x => by
    rw [show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk2 : ¬ ((k : ℤ) + 2 < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.body → w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkm, hkn, hkp] at h
    exact h.1 (by omega)
  have ht0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hw0 := hD w hw
      simp [Defined, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, Toolkit.toInt_two I,
        Toolkit.toInt_neg_one I, hw0]
  · filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hw0, hm, hn, hp,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, hm1', hmn1', zpow_ne_zero]
  · simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.result) = fun w =>
          w ^ (m + 1) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 2) * ((m : 𝕜) + 1)⁻¹ +
          -1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2) * w ^ (m + n + 1) *
            I.cos (env "a" + env "b" * w ^ n) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ +
          -1 * env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) ^ 2 *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I1" w +
          env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) * ((k : 𝕜) + 2 - 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hm, hn, hp, e1, e2, e3, e4,
        e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2]
      try ring_nf
      try simp
    rw [hfun]
    set u : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w ^ n with hu
    have hU : HasDerivAt u (env "b" * ((n : 𝕜) * t ^ (n - 1))) t := by
      have := ((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "b")).const_add (env "a")
      convert this using 1
    have hA : HasDerivAt (fun w : 𝕜 => w ^ (m + 1)) (((m : 𝕜) + 1) * t ^ m) t := by
      have := hasDerivAt_zpow (m + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hB : HasDerivAt (fun w : 𝕜 => w ^ (m + n + 1)) (((m : 𝕜) + n + 1) * t ^ (m + n)) t := by
      have := hasDerivAt_zpow (m + n + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hS : HasDerivAt (fun w => I.sin (u w)) (I.cos (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hs (u t)).comp t hU
    have hC : HasDerivAt (fun w => I.cos (u w)) (-I.sin (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hc (u t)).comp t hU
    have hS2 := hS.pow (k + 2)
    have hS1 := hS.pow (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hS2 hS1
    refine (((((hA.mul hS2).mul_const _).add
      ((((hB.const_mul (-1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2))).mul hC).mul hS1).mul_const _)).add
      (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2,
      Toolkit.toInt_two I, Toolkit.toInt_neg_one I, u]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, zpow_add₀ ht0]
    simp only [zpow_add₀ ht0, zpow_sub_one₀ ht0, zpow_one, h2n]
    have h1 := mul_inv_cancel₀ hm1'
    have h2 := mul_inv_cancel₀ hmn1'
    have h3 := mul_inv_cancel₀ ht0
    have hsc' := hsc (env "a" + env "b" * t ^ n)
    set s := I.sin (env "a" + env "b" * t ^ n)
    set c := I.cos (env "a" + env "b" * t ^ n)
    set X := t ^ m
    set Y := t ^ n
    set ti := t⁻¹
    set i1 := ((m : 𝕜) + 1)⁻¹
    set i2 := ((m : 𝕜) + n + 1)⁻¹
    set K := (k : 𝕜)
    set N := (n : 𝕜)
    set M := (m : 𝕜)
    set B := env "b"
    linear_combination (-X*s ^ k*(-K^2*N*Y^2*B^2*c^2*i2*t*ti - K^2*N*Y^2*B^2*i2*s^2 + K^2*N*Y^2*B^2*i2 - 3*K*N*Y^2*B^2*c^2*i2*t*ti + K*N*Y^2*B^2*i2*s^2*t*ti - 4*K*N*Y^2*B^2*i2*s^2 + 3*K*N*Y^2*B^2*i2 - 2*N*Y^2*B^2*c^2*i2*t*ti + 2*N*Y^2*B^2*i2*s^2*t*ti - 4*N*Y^2*B^2*i2*s^2 + 2*N*Y^2*B^2*i2 - s^2)) * h1 +
      (X*Y*B*s ^ k*(K + 2)*(-K*N*Y*B*c^2*i1*t*ti - K*N*Y*B*i1*s^2 + K*N*Y*B*i1 + K*Y*B*c^2*t*ti + K*Y*B*s^2 - K*Y*B - N*Y*B*c^2*i1*t*ti + N*Y*B*i1*s^2*t*ti - 2*N*Y*B*i1*s^2 + N*Y*B*i1 - N*c*i1*s + Y*B*c^2*t*ti - Y*B*s^2*t*ti + 2*Y*B*s^2 - Y*B)) * h2 +
      (X*Y*B*s ^ k*(K + 2)*(-K*M*Y*B*c^2*i2 - K*N*Y*B*c^2*i1 - K*Y*B*c^2*i2 + K*Y*B*c^2 - M*Y*B*c^2*i2 + M*Y*B*i2*s^2 - N*Y*B*c^2*i1 + N*Y*B*i1*s^2 + N*c*i1*s - Y*B*c^2*i2 + Y*B*c^2 + Y*B*i2*s^2 - Y*B*s^2)) * h3 +
      (-X*Y^2*B^2*s ^ k*(K + 1)*(K + 2)*(M*i2 + N*i1 + i2 - 1)) * hsc'

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

end OSR.Rubi
