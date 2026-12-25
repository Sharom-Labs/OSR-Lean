module

public import OSR.Rubi.C4.S4_3_1_2.StatedOffCutSubstitution
import OSR.Rubi.C4.S4_3_1_2.ProofsOffCutSubstitution

@[expose] public section

/-! # Rubi section 4.3.1.2: factors with a power of a square, over ℝ -/

namespace OSR.Rubi.S4_3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ the new base is a square, so it is positive wherever the integrand has a value. -/
theorem rule30_offCut_v2fractional_real : CRule.HoldsFX rule30_offCut.heads rule30_offCut .real :=
  ⟨by simp [Supported, rule30_offCut.heads], fun E _ => rule30_offCut_substF (Laws.realWith E) openMaps_real
    (bases_real E _ _ [] _ fun env _ x hN _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have L := Laws.realWith E
      have hF := hN.self_of_nhds
      slope_values [rule30_offCut] at hF ⊢
      exact .inl (sq_pos_of_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.2))))⟩

end OSR.Rubi.S4_3_1_2
