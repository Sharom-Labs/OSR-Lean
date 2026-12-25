module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.C7.S7_3_2.Stated
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RewrittenIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: `arctanh` of a monomial as two logarithms, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [rule11] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem rule12_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [rule12] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hx : P.powDefined t (env "n") := by tauto
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have w0 : ¬env "c" * P.pow t (env "n") = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul w0
    obtain ⟨d1, e1⟩ := inverse_monomial (c := env "c") L hx
    have e2 : -1 * P.pow t (-1 * env "n") * (env "c")⁻¹ = -(env "c" * P.pow t (env "n"))⁻¹ := by rw [← e1]; ring
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms V hT rfl
    rw [e2, e1, e]
    exact ⟨by tauto, rfl⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_rewrite (.complexWith E) (InvValues.complexWith E)⟩

end

end OSR.Rubi.S7_3_2
