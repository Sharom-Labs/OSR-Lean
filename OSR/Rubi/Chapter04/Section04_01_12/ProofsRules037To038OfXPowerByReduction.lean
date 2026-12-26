module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import OSR.Decide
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

/-- Integration by parts: `∫ (e x)^m sin(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    ReductionHolds I "x" rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.conditions rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.body rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.result
      rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkn] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hmlt : m < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.sin (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          -1 * env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.sin (env "c" + env "d" * w ^ n))
        (I.cos (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin

/-- Integration by parts: `∫ (e x)^m cos(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.conditions rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.body rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.result
      rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkn] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hmlt : m < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.cos (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.cos (env "c" + env "d" * w ^ n))
        (-I.sin (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_cos

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_cos

end

end OSR.Rubi
