module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.C7.S7_3_1.Stated
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RewrittenIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: `arctanh` of a monomial and of its inverse, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [rule3] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem rule4_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [rule4] at ht ⊢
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

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem rule5_power_rewrite [CharZero 𝕜] (L : Laws I P) (_ : InvValues I) :
    AntiderivRecHoldsF I P "x" rule5_power.conditions rule5_power.body rule5_power.result rule5_power.integrals :=
  L.rec_rewrite (by decide) fun env hc t ht => by
    simp only [rule5_power] at hc ht ⊢
    read_rule at hc ht ⊢
    have hx : P.powDefined t (env "n") := by tauto
    obtain ⟨d1, e1⟩ := inverse_monomial (c := env "c") L hx
    have w0 := L.alg.ne_zero _ _ hx
    have h0 : ¬(env "c" * P.pow t (env "n"))⁻¹ = 0 := inv_ne_zero (mul_ne_zero hc w0)
    rw [e1, inv_inv]
    exact ⟨by tauto, rfl⟩

theorem rule5_power_v2fractional_real : CRule.HoldsFX rule5_power.heads rule5_power .real :=
  ⟨by simp [Supported, rule5_power.heads], fun E _ => rule5_power_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule5_power_v2fractional_complex : CRule.HoldsFX rule5_power.heads rule5_power .complex :=
  ⟨by simp [Supported, rule5_power.heads], fun E _ => rule5_power_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem rule6_rewrite [CharZero 𝕜] (L : Laws I P) (_ : InvValues I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [rule6] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hx : P.powDefined t (env "n") := by tauto
    have w0 : ¬env "c" * P.pow t (env "n") = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul w0
    obtain ⟨d1, e1⟩ := inverse_monomial (c := env "c") L hx
    rw [e1]
    exact ⟨by tauto, rfl⟩

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_rewrite (.complexWith E) (InvValues.complexWith E)⟩

end

end OSR.Rubi.S7_3_1
