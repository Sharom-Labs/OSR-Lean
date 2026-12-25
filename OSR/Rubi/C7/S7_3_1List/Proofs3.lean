module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.C7.S7_3_1List.Stated
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.RewrittenIntegrand
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: integration by parts and rewriting, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_1List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals := by
  refine L.rec_one fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [listRule1] at ht ⊢
  read_rule at ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  have dA := ((ic.arctanh_at _ hT).comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b") |>.const_add (env "a")
  have hB := (hasDerivAt_id' t).fun_mul ((L.pow.deriv _ _ hw).comp t dA)
  have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
  refine ⟨fun v => v * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * v)) (env "p"), fun _ => -1 * env "b" * env "c" * env "p", _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · simp only [Function.comp_apply, e1, e2]
    ring_nf
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem listRule1_v2fractional_real : CRule.HoldsFX listRule1.heads listRule1 .real :=
  ⟨by simp [Supported, listRule1.heads], fun E _ => listRule1_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem listRule1_v2fractional_complex : CRule.HoldsFX listRule1.heads listRule1 .complex :=
  ⟨by simp [Supported, listRule1.heads], fun E _ => listRule1_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem listRule170_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" listRule170.conditions listRule170.body listRule170.result listRule170.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [listRule170] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem listRule170_v2fractional_real : CRule.HoldsFX listRule170.heads listRule170 .real :=
  ⟨by simp [Supported, listRule170.heads], fun E _ => listRule170_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem listRule170_v2fractional_complex : CRule.HoldsFX listRule170.heads listRule170 .complex :=
  ⟨by simp [Supported, listRule170.heads], fun E _ => listRule170_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem listRule176_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" listRule176.conditions listRule176.body listRule176.result listRule176.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [listRule176] at ht ⊢
    read_rule at ht ⊢
    have two : ¬(2 : 𝕜) = 0 := two_ne_zero
    have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨l1, l2, e⟩ := arctanh_as_logarithms (v := -1 * env "c" * P.pow t (env "n")) V hT (by ring)
    rw [e]
    exact ⟨by tauto, rfl⟩

theorem listRule176_v2fractional_real : CRule.HoldsFX listRule176.heads listRule176 .real :=
  ⟨by simp [Supported, listRule176.heads], fun E _ => listRule176_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem listRule176_v2fractional_complex : CRule.HoldsFX listRule176.heads listRule176 .complex :=
  ⟨by simp [Supported, listRule176.heads], fun E _ => listRule176_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem listRule171_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" listRule171.conditions listRule171.body listRule171.result listRule171.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [listRule171] at ht ⊢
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

theorem listRule171_v2fractional_real : CRule.HoldsFX listRule171.heads listRule171 .real :=
  ⟨by simp [Supported, listRule171.heads], fun E _ => listRule171_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem listRule171_v2fractional_complex : CRule.HoldsFX listRule171.heads listRule171 .complex :=
  ⟨by simp [Supported, listRule171.heads], fun E _ => listRule171_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem listRule177_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" listRule177.conditions listRule177.body listRule177.result listRule177.integrals :=
  L.rec_rewrite (by decide) fun env _ t ht => by
    simp only [listRule177] at ht ⊢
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

theorem listRule177_v2fractional_real : CRule.HoldsFX listRule177.heads listRule177 .real :=
  ⟨by simp [Supported, listRule177.heads], fun E _ => listRule177_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem listRule177_v2fractional_complex : CRule.HoldsFX listRule177.heads listRule177 .complex :=
  ⟨by simp [Supported, listRule177.heads], fun E _ => listRule177_rewrite (.complexWith E) (InvValues.complexWith E)⟩

end

end OSR.Rubi.S7_3_1List
