module

public import OSR.Rubi.C4.S4_1_7.StatedOffCutSubstitution
import OSR.Rubi.C4.S4_1_7.ProofsOffCutSubstitution

@[expose] public section

/-! # Rubi section 4.1.7: factors with a power of a square, over ℝ -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rule21_offCut_v2fractional_real : CRule.HoldsFX rule21_offCut.heads rule21_offCut .real :=
  ⟨by simp [Supported, rule21_offCut.heads], fun E _ => rule21_offCut_substF (Laws.realWith E) openMaps_real
    (bases_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := Laws.realWith E
      have hF := hN.self_of_nhds
      slope_values [rule21_offCut] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1))))⟩

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rule25_offCut_v2fractional_real : CRule.HoldsFX rule25_offCut.heads rule25_offCut .real :=
  ⟨by simp [Supported, rule25_offCut.heads], fun E _ => rule25_offCut_substF (Laws.realWith E) openMaps_real
    (bases_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := Laws.realWith E
      have hF := hN.self_of_nhds
      slope_values [rule25_offCut] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1))))⟩

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rule34_offCut_v2fractional_real : CRule.HoldsFX rule34_offCut.heads rule34_offCut .real :=
  ⟨by simp [Supported, rule34_offCut.heads], fun E _ => rule34_offCut_substF (Laws.realWith E) openMaps_real
    (bases_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := Laws.realWith E
      have hF := hN.self_of_nhds
      slope_values [rule34_offCut] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.1))))⟩

end OSR.Rubi.S4_1_7
