module

public import OSR.Toolkit.RealLinePowerLaws

@[expose] public section
noncomputable section

/-! # Section 1.1.1.1: the laws of the real and the complex powers. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section01_01_01_01.PowerLaws.real : Toolkit.PowerLaws FieldInterpretation.real PowerExtension.real where
  pow_ne u p h := by
    change u ^ p ≠ 0
    rcases h with h | ⟨h, k, rfl⟩
    · exact (Real.rpow_pos_of_pos h p).ne'
    · rw [Real.rpow_intCast]; exact zpow_ne_zero k h
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k h := by
    change u ^ (p * (k : ℝ)) = (u ^ p) ^ k
    rcases h with h | ⟨h, j, rfl⟩
    · rw [Real.rpow_mul h.le, Real.rpow_intCast]
    · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h h' := by
    change u ^ (p + q) = u ^ p * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.rpow_add h p q
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Real.rpow_add h' _ _
    · rw [Real.rpow_add_intCast h, Real.rpow_intCast, Real.rpow_intCast]
  pos_defined e q h := Or.inl h
  pos_mul_defined e u q he h := h.elim (fun h => Or.inl (mul_pos he h))
    fun ⟨hu, hk⟩ => Or.inr ⟨mul_ne_zero (ne_of_gt he) hu, hk⟩
  pos_mul_pow e u q he h := by
    change (e * u) ^ q = e ^ q * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.mul_rpow (le_of_lt he) h.le
    · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

theorem Section01_01_01_01.PowerLaws.complex : Toolkit.PowerLaws FieldInterpretation.complex PowerExtension.complex where
  pow_ne u p h := by
    change u ^ p ≠ 0
    have hu : u ≠ 0 := PowerDerivativeLaws.complex.ne_zero u p h
    rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k _ := Complex.cpow_mul_int u p k
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h _ := Complex.cpow_add p q (PowerDerivativeLaws.complex.ne_zero u p h)
  pos_defined e q h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos h
    exact Or.inl (Complex.ofReal_mem_slitPlane.2 hr)
  pos_mul_defined e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos he
    rcases h with h | ⟨h, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact Or.inr ⟨mul_ne_zero (by exact_mod_cast hr.ne') h, hk⟩
  pos_mul_pow e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos he
    have hu : u ≠ 0 := PowerDerivativeLaws.complex.ne_zero u q h
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change ((r : ℂ) * u) ^ q = (r : ℂ) ^ q * u ^ q
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hu), Complex.cpow_def_of_ne_zero hr',
      Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
      Complex.ofReal_log hr.le, add_mul]

end

end OSR.Rubi
