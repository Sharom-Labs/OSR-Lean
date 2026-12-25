module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.Rubi.C4.S4_1_6.StatedPhaseRadius
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.Phase
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: a sum of a cosine and a sine as one cosine -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule4_nonzero_radius_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩) (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4_nonzero_radius.conditions rule4_nonzero_radius.body rule4_nonzero_radius.result rule4_nonzero_radius.integrals := by
  intro env hcs t hF
  simp [rule4_nonzero_radius, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, A.dom, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have h : env "b" ^ 2 + env "c" ^ 2 ≠ 0 := L.of_root_ne hcs.1 hcs.2
  simp only [phase_eq A h]
  exact ⟨⟨⟨⟨hcs.1, h⟩, hF.1⟩, hF.2⟩, fun Φ hΦ => hΦ⟩

theorem rule4_nonzero_radius_v2fractional_real : CRule.HoldsFX rule4_nonzero_radius.heads rule4_nonzero_radius .real :=
  ⟨atan2_supported_real, fun E hE => rule4_nonzero_radius_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE) (Laws.realWith E)⟩

theorem rule4_nonzero_radius_v2fractional_complex : CRule.HoldsFX rule4_nonzero_radius.heads rule4_nonzero_radius .complex :=
  ⟨atan2_supported_complex, fun E hE => rule4_nonzero_radius_holdsF (PowerCalc.complexWith E) (PhaseCalc.complex hE) (Laws.complexWith E)⟩

end OSR.Rubi.S4_1_6
