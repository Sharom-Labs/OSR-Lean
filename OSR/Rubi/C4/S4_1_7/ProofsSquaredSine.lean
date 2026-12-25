module

public import OSR.Rubi.C4.S4_1_7.Stated3
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.7: the substitution sin(e + f x)^2 -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule37_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals rule37.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule37] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M, hM'⟩, ⟨N, hN⟩, ⟨hd, hφ⟩, f0, -⟩ := hc
  generalize I.ext.fn "ff" [e, f] = φ at *
  obtain rfl : m = ((2 * M + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM'
  obtain rfl : n = ((2 * N : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN
  refine ⟨P.pow φ (((M + 1 : ℤ) : 𝕜)) * (2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hT, hm⟩, -, hB⟩ := hF
  have c0 := L.fn.tan_ne _ hT
  have T0 := L.pow.ne_zero _ _ hm
  have q := L.fn.sq (e + f * x)
  have E1 : (((2 * M + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((M + 1 : ℤ) : 𝕜) := by push_cast at hM' ⊢; linear_combination hM'
  have E2 : 1 + -1 * φ * (I.sin (e + f * x) ^ 2 * φ⁻¹) = I.cos (e + f * x) ^ 2 := by field_simp; linear_combination -q
  rw [E1, E2, hM', hN]
  rw [L.fn.tan_eq] at T0
  have s0 := left_ne_zero_of_mul T0
  have W0 : I.sin (e + f * x) ^ 2 * φ⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 s0) (inv_ne_zero hφ)
  have E3 : b * P.pow φ N * P.pow (I.sin (e + f * x) ^ 2 * φ⁻¹) N = b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜) := by
    simp only [L.pow.pow_int]
    have := zpow_ne_zero N hφ
    rw [mul_zpow, inv_zpow, show I.sin (e + f * x) ^ (2 * N) = (I.sin (e + f * x) ^ 2) ^ N by rw [zpow_mul]; norm_cast]
    field_simp
  rw [E3]
  have C2 := pow_ne_zero 2 c0
  refine ⟨⟨hd, hφ⟩, ⟨⟨L.pow.int_defined _ _ W0, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, L.pow.int_defined _ _ W0⟩, hB⟩,
    ⟨hd, L.pow.int_defined _ _ C2⟩, ?_⟩, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, mul_ne_zero two_ne_zero f0⟩, rfl, ?_, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero _ C2
  · generalize P.pow (b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜)) p = X
    simp only [L.pow.pow_int, L.fn.tan_eq]
    rw [zpow_add_one₀ hφ, zpow_add_one₀ C2, zpow_add_one₀ T0, mul_zpow (I.sin (e + f * x) ^ 2), inv_zpow,
      show (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ^ (2 * M) = (I.sin (e + f * x) ^ 2) ^ M * ((I.cos (e + f * x) ^ 2) ^ M)⁻¹ by
        rw [zpow_mul, ← inv_zpow, ← mul_zpow]; norm_cast; rw [mul_pow, inv_pow]]
    have := zpow_ne_zero M hφ
    have := zpow_ne_zero M C2
    generalize (I.sin (e + f * x) ^ 2) ^ M = Y
    field_simp
  · rw [pow_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) (mul_ne_zero c0 f0)) (inv_ne_zero hφ)

theorem rule64_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals rule64.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule64] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M, hM'⟩, ⟨N, hN⟩, ⟨hd, hφ⟩, f0, -⟩ := hc
  generalize I.ext.fn "ff" [e, f] = φ at *
  obtain rfl : m = ((2 * M + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM'
  obtain rfl : n = ((2 * N : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hN
  refine ⟨P.pow φ (((M + 1 : ℤ) : 𝕜)) * (2 * f)⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨⟨hT, hm⟩, -, hB⟩ := hF
  have c0 := L.fn.tan_ne _ hT
  have T0 := L.pow.ne_zero _ _ hm
  have q := L.fn.sq (e + f * x)
  have E1 : (((2 * M + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((M + 1 : ℤ) : 𝕜) := by push_cast at hM' ⊢; linear_combination hM'
  have E2 : 1 + -1 * φ * (I.sin (e + f * x) ^ 2 * φ⁻¹) = I.cos (e + f * x) ^ 2 := by field_simp; linear_combination -q
  rw [E1, E2, hM', hN]
  rw [L.fn.tan_eq] at T0
  have s0 := left_ne_zero_of_mul T0
  have W0 : I.sin (e + f * x) ^ 2 * φ⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 s0) (inv_ne_zero hφ)
  have E3 : a + b * P.pow φ N * P.pow (I.sin (e + f * x) ^ 2 * φ⁻¹) N = a + b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜) := by
    simp only [L.pow.pow_int]
    have := zpow_ne_zero N hφ
    rw [mul_zpow, inv_zpow, show I.sin (e + f * x) ^ (2 * N) = (I.sin (e + f * x) ^ 2) ^ N by rw [zpow_mul]; norm_cast]
    field_simp
  rw [E3]
  have C2 := pow_ne_zero 2 c0
  refine ⟨⟨hd, hφ⟩, ⟨⟨L.pow.int_defined _ _ W0, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, L.pow.int_defined _ _ W0⟩, hB⟩,
    ⟨hd, L.pow.int_defined _ _ C2⟩, ?_⟩, ⟨⟨hd, L.pow.int_defined _ _ hφ⟩, mul_ne_zero two_ne_zero f0⟩, rfl, ?_, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero _ C2
  · generalize P.pow (a + b * P.pow (I.sin (e + f * x)) ((2 * N : ℤ) : 𝕜)) p = X
    simp only [L.pow.pow_int, L.fn.tan_eq]
    rw [zpow_add_one₀ hφ, zpow_add_one₀ C2, zpow_add_one₀ T0, mul_zpow (I.sin (e + f * x) ^ 2), inv_zpow,
      show (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ^ (2 * M) = (I.sin (e + f * x) ^ 2) ^ M * ((I.cos (e + f * x) ^ 2) ^ M)⁻¹ by
        rw [zpow_mul, ← inv_zpow, ← mul_zpow]; norm_cast; rw [mul_pow, inv_pow]]
    have := zpow_ne_zero M hφ
    have := zpow_ne_zero M C2
    generalize (I.sin (e + f * x) ^ 2) ^ M = Y
    field_simp
  · rw [pow_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero s0) (mul_ne_zero c0 f0)) (inv_ne_zero hφ)

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_substF (Laws.realWith E) openMaps_real⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_substF (Laws.complexWith E) openMaps_complex⟩

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun E _ => rule64_substF (Laws.realWith E) openMaps_real⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads], fun E _ => rule64_substF (Laws.complexWith E) openMaps_complex⟩

end OSR.Rubi.S4_1_7
