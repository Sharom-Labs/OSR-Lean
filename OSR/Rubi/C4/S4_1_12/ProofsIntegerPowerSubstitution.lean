module

public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.12: substitutions with integer powers -/

namespace OSR.Rubi.S4_1_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule81_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule81.conditions rule81.body rule81.result rule81.integrals rule81.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule81] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨n0, hJ⟩ : n ≠ 0 ∧ ∃ k : ℤ, 1 * n⁻¹ = k := by tauto
  have f0 : f ≠ 0 := by tauto
  clear hc
  refine ⟨1 * (n * f)⁻¹, .of_forall fun x hF => ?_⟩
  have hn : P.powDefined (e + f * x) n := by tauto
  have u0 := L.pow.ne_zero _ _ hn
  have y0 := L.alg.ne_zero _ _ hn
  have hy : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹) := by
    obtain ⟨J, hJ⟩ := hJ
    rw [hJ]
    exact L.pow.int_defined _ J y0
  have hy1 : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹ + -1) := by simpa using L.pow.shift_defined _ _ (-1) hy
  obtain ⟨z0, z1⟩ := L.pow_zero_exponent u0
  have e1 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹) = e + f * x := by
    have := (L.pow_pow_mul (e := 1) hJ hn z0 (by field_simp; ring)).2
    rw [(L.pow_one_exponent u0).2, z1, mul_one] at this
    exact this.symm
  have e2 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹ + -1) = (e + f * x) * (P.pow (e + f * x) n)⁻¹ := by
    have := L.pow.pow_add_int (P.pow (e + f * x) n) (1 * n⁻¹) (-1) y0
    rw [e1] at this
    simpa using this
  have dn : P.powDefined (e + f * x) (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) hn
  have e3 : P.pow (e + f * x) (n + -1) = P.pow (e + f * x) n * (e + f * x)⁻¹ := by
    simpa using L.pow.pow_add_int (e + f * x) n (-1) u0
  have e4 : g + -1 * e * h * f⁻¹ + h * (e + f * x) * f⁻¹ = g + h * x := by field_simp; ring
  rw [e1, e2, e4, e3]
  refine ⟨hn, ⟨hF.2.2, ⟨n0, hy1⟩, ⟨f0, ⟨n0, hy⟩, f0⟩, hF.1⟩, mul_ne_zero n0 f0, rfl, ?_, ?_⟩
  · field_simp
  · exact mul_ne_zero (mul_ne_zero n0 (mul_ne_zero y0 (inv_ne_zero u0))) f0

theorem rule82_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule82.conditions rule82.body rule82.result rule82.integrals rule82.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule82] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨n0, hJ⟩ : n ≠ 0 ∧ ∃ k : ℤ, 1 * n⁻¹ = k := by tauto
  have f0 : f ≠ 0 := by tauto
  clear hc
  refine ⟨1 * (n * f)⁻¹, .of_forall fun x hF => ?_⟩
  have hn : P.powDefined (e + f * x) n := by tauto
  have u0 := L.pow.ne_zero _ _ hn
  have y0 := L.alg.ne_zero _ _ hn
  have hy : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹) := by
    obtain ⟨J, hJ⟩ := hJ
    rw [hJ]
    exact L.pow.int_defined _ J y0
  have hy1 : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹ + -1) := by simpa using L.pow.shift_defined _ _ (-1) hy
  obtain ⟨z0, z1⟩ := L.pow_zero_exponent u0
  have e1 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹) = e + f * x := by
    have := (L.pow_pow_mul (e := 1) hJ hn z0 (by field_simp; ring)).2
    rw [(L.pow_one_exponent u0).2, z1, mul_one] at this
    exact this.symm
  have e2 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹ + -1) = (e + f * x) * (P.pow (e + f * x) n)⁻¹ := by
    have := L.pow.pow_add_int (P.pow (e + f * x) n) (1 * n⁻¹) (-1) y0
    rw [e1] at this
    simpa using this
  have dn : P.powDefined (e + f * x) (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) hn
  have e3 : P.pow (e + f * x) (n + -1) = P.pow (e + f * x) n * (e + f * x)⁻¹ := by
    simpa using L.pow.pow_add_int (e + f * x) n (-1) u0
  have e4 : g + -1 * e * h * f⁻¹ + h * (e + f * x) * f⁻¹ = g + h * x := by field_simp; ring
  rw [e1, e2, e4, e3]
  refine ⟨hn, ⟨hF.2.2, ⟨n0, hy1⟩, ⟨f0, ⟨n0, hy⟩, f0⟩, hF.1⟩, mul_ne_zero n0 f0, rfl, ?_, ?_⟩
  · field_simp
  · exact mul_ne_zero (mul_ne_zero n0 (mul_ne_zero y0 (inv_ne_zero u0))) f0

theorem rule81_fractional_real : CRule.HoldsF rule81 .real := rule81_substF Laws.real openMaps_real

theorem rule81_fractional_complex : CRule.HoldsF rule81 .complex := rule81_substF Laws.complex openMaps_complex

theorem rule82_fractional_real : CRule.HoldsF rule82 .real := rule82_substF Laws.real openMaps_real

theorem rule82_fractional_complex : CRule.HoldsF rule82 .complex := rule82_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_1_12
