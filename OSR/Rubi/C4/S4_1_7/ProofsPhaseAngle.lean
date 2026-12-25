module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.Rubi.C4.S4_1_7.StatedPhaseAngle
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.Phase
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.7: a sum of a sine and a cosine as one sine -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule75_defined_angle_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩) (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75_defined_angle.conditions rule75_defined_angle.body rule75_defined_angle.result rule75_defined_angle.integrals := by
  intro env hcs t hF
  simp [rule75_defined_angle, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "c", env "d"] := by tauto
  obtain ⟨hr, h⟩ := A.dom _ _ hd
  have e : ∀ v, I.root (env "c" ^ 2 + env "d" ^ 2) 2 * I.sin (I.ext.head ⟨"rubi1", "Atan2"⟩ [env "c", env "d"] + env "e" + env "f" * v) =
      env "c" * I.sin (env "e" + env "f" * v) + env "d" * I.cos (env "e" + env "f" * v) := fun v => by
    rw [add_assoc, A.sin_add _ _ _ h]
  simp only [e]
  exact ⟨⟨⟨hr, hd⟩, hF⟩, fun Φ hΦ => hΦ⟩

theorem rule75_defined_angle_v2fractional_real : CRule.HoldsFX rule75_defined_angle.heads rule75_defined_angle .real :=
  ⟨atan2_supported_real, fun E hE => rule75_defined_angle_holdsF (PowerCalc.realWith E) (PhaseCalc.real hE) (Laws.realWith E)⟩

theorem rule75_defined_angle_v2fractional_complex : CRule.HoldsFX rule75_defined_angle.heads rule75_defined_angle .complex :=
  ⟨atan2_supported_complex, fun E hE => rule75_defined_angle_holdsF (PowerCalc.complexWith E) (PhaseCalc.complex hE) (Laws.complexWith E)⟩

end OSR.Rubi.S4_1_7
