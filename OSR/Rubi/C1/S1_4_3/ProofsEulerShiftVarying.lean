module

public import OSR.Rubi.C1.S1_4_3.StatedEulerShift
import OSR.Rubi.C1.S1_4_3.ProofsEulerShift
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-!
# Rubi section 1.4.3: Euler's substitution with a linear term, where `y` is not constant
-/

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule16_varying_v2fractional_real : CRule.HoldsFX rule16_varying.heads rule16_varying .real := by
  refine holdsFX_subst_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule16_varying.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.realWith E
    intro env hc ⟨t, hF⟩
    have hc := L.conds hc
    replace hF := hF.mono fun v h => (L.read _ _).2.1 h
    simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
    simp only [(L.read _ _).2, (L.read _ _).1]
    simp only [rule16_varying] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
    obtain ⟨he, f0, hbc⟩ := hc
    obtain ⟨s, hs⟩ := euler_covers (d := d) he f0 hbc (S := fun y => (PowerExt.realWith E).powDefined y n ∧ (PowerExt.realWith E).powDefined (g + h * (PowerExt.realWith E).pow y n) p)
      (fun y ⟨h1, h2⟩ => (powDefined_stable E continuousAt_id h1).and (powDefined_stable E (u := fun z => g + h * z ^ n)
        (((Real.continuousAt_rpow_const y n (.inl (L.pow.ne_zero _ _ h1))).const_mul h).const_add g) h2))
      (hF.mono fun v h => ⟨h.1.1.2, h.1.2, h.2⟩)
    refine ⟨s, hs.mono fun v ⟨q, k, w⟩ => ?_⟩
    have r1 : (Interp.real.withExt E).rootDefined (a + b * v + c * v ^ 2) 2 := ⟨by simp [intValue?_eq], q.le⟩
    exact ⟨⟨⟨r1, k.1⟩, k.2⟩, r1, pow_pos (abs_pos.2 w) 2 |>.trans_eq (sq_abs _)⟩
  · have L := Laws.realWith E
    refine rule16_subst (Laws.realWith E) (.realWith E) (fun ρ => -2 * ρ "d" * ρ "e" + ρ "b" * ρ "f" ^ 2 + 2 * ρ "e" * (ρ "d" + ρ "e" * ρ "x" + ρ "f" * (Interp.real.withExt E).root (ρ "a" + ρ "b" * ρ "x" + ρ "c" * ρ "x" ^ 2) 2) ≠ 0) (fun ρ h => ?_) (fun ρ => ?_) fun env t hc hF => ?_
    · obtain ⟨h1, h2⟩ := (definedF_cutAway_real _ _).1 h
      have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
      rw [(L.read _ _).1] at h2
      refine ⟨(L.read _ _).2.1 h1, ?_⟩
      read_rule at h2
      exact fun h => h2.ne' (by rw [h]; ring)
    · rw [evalF_cutAway, (L.read _ _).1]; rfl
    · simp only [rule16_varying] at hc hF
      read_rule at hc hF
      exact ⟨⟨hc.1, hc.2.1⟩, hF.mono fun v h => h.2⟩

theorem rule17_varying_v2fractional_real : CRule.HoldsFX rule17_varying.heads rule17_varying .real := by
  refine holdsFX_subst_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17_varying.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.realWith E
    intro env hc ⟨t, hF⟩
    have hc := L.conds hc
    replace hF := hF.mono fun v h => (L.read _ _).2.1 h
    simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
    simp only [(L.read _ _).2, (L.read _ _).1]
    simp only [rule17_varying] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "g" = g, env "h" = h, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "p" = p at hc hF ⊢
    obtain ⟨he, f0, c0⟩ := hc
    obtain ⟨s, hs⟩ := euler_covers (b := 0) (d := d) he f0 (.inl c0) (S := fun y => (PowerExt.realWith E).powDefined y n ∧ (PowerExt.realWith E).powDefined (g + h * (PowerExt.realWith E).pow y n) p)
      (fun y ⟨h1, h2⟩ => (powDefined_stable E continuousAt_id h1).and (powDefined_stable E (u := fun z => g + h * z ^ n)
        (((Real.continuousAt_rpow_const y n (.inl (L.pow.ne_zero _ _ h1))).const_mul h).const_add g) h2))
      (hF.mono fun v h => (by simpa [show ∀ x, (Interp.real.withExt E).root x 2 = √x from fun _ => rfl] using (⟨h.1.1.2, h.1.2, h.2⟩ : _ ∧ _)))
    refine ⟨s, hs.mono fun v ⟨q, k, w⟩ => ?_⟩
    simp only [zero_mul, add_zero, mul_zero] at q k w
    have w : e * v + f * √(a + c * v ^ 2) ≠ 0 := fun h => w (by linear_combination 2 * e * h)
    have r1 : (Interp.real.withExt E).rootDefined (a + c * v ^ 2) 2 := ⟨by simp [intValue?_eq], q.le⟩
    exact ⟨⟨⟨r1, k.1⟩, k.2⟩, r1, pow_pos (abs_pos.2 w) 2 |>.trans_eq (sq_abs _)⟩
  · have L := Laws.realWith E
    refine rule17_subst (Laws.realWith E) (.realWith E) (fun ρ => ρ "e" * ρ "x" + ρ "f" * (Interp.real.withExt E).root (ρ "a" + ρ "c" * ρ "x" ^ 2) 2 ≠ 0) (fun ρ h => ?_) (fun ρ => ?_) fun env t hc hF => ?_
    · obtain ⟨h1, h2⟩ := (definedF_cutAway_real _ _).1 h
      have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
      rw [(L.read _ _).1] at h2
      refine ⟨(L.read _ _).2.1 h1, ?_⟩
      read_rule at h2
      exact fun h => h2.ne' (by rw [h]; ring)
    · rw [evalF_cutAway, (L.read _ _).1]; rfl
    · simp only [rule17_varying] at hc hF
      read_rule at hc hF
      exact ⟨hc, hF.mono fun v h => h.2⟩

theorem rule21_varying_v2fractional_real : CRule.HoldsFX rule21_varying.heads rule21_varying .real := by
  refine holdsFX_subst_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21_varying.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.realWith E
    intro env hc ⟨t, hF⟩
    have hc := L.conds hc
    replace hF := hF.mono fun v h => (L.read _ _).2.1 h
    simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
    simp only [(L.read _ _).2, (L.read _ _).1]
    simp only [rule21_varying] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "g" = g, env "h" = h, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
    obtain ⟨he, hi, hh, ⟨k, hk⟩, hm, f0, c0⟩ := hc
    have i0 : i * c⁻¹ ≠ 0 := by
      have := L.pow.ne_zero _ _ hF.self_of_nhds.1
      refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
      rw [z] at hi hh
      have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
      have h0 : h = 0 := (mul_eq_zero.1 (by linear_combination hh : c * h = 0)).resolve_left c0
      rw [z, g0, h0]; ring
    obtain ⟨s, hs⟩ := euler_covers (d := d) he f0 (.inl c0) (S := fun y => (PowerExt.realWith E).powDefined y n)
      (fun y h1 => powDefined_stable E continuousAt_id h1)
      (hF.mono fun v h => ⟨h.2.1.2, h.2.2⟩)
    refine ⟨s, hs.mono fun v ⟨q, k, w⟩ => ?_⟩
    have r1 : (Interp.real.withExt E).rootDefined (a + b * v + c * v ^ 2) 2 := ⟨by simp [intValue?_eq], q.le⟩
    have s1 : g + h * v + i * v ^ 2 = i * c⁻¹ * (a + b * v + c * v ^ 2) := by
      field_simp; linear_combination hi + v * hh
    have m1 : (PowerExt.realWith E).powDefined (g + h * v + i * v ^ 2) m := by
      rw [s1]; exact (NearLaws.realWith E).scale_mul _ _ _ (hm.imp id fun h => h.2) i0 (.inl q)
    exact ⟨⟨m1, r1, k⟩, r1, pow_pos (abs_pos.2 w) 2 |>.trans_eq (sq_abs _)⟩
  · have L := Laws.realWith E
    refine rule21_subst (Laws.realWith E) (NearLaws.realWith E) (.realWith E) (.realWith E) (fun ρ => -2 * ρ "d" * ρ "e" + ρ "b" * ρ "f" ^ 2 + 2 * ρ "e" * (ρ "d" + ρ "e" * ρ "x" + ρ "f" * (Interp.real.withExt E).root (ρ "a" + ρ "b" * ρ "x" + ρ "c" * ρ "x" ^ 2) 2) ≠ 0) (fun ρ h => ?_) (fun ρ => ?_) fun env t hc hF => ?_
    · obtain ⟨h1, h2⟩ := (definedF_cutAway_real _ _).1 h
      have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
      rw [(L.read _ _).1] at h2
      refine ⟨(L.read _ _).2.1 h1, ?_⟩
      read_rule at h2
      exact fun h => h2.ne' (by rw [h]; ring)
    · rw [evalF_cutAway, (L.read _ _).1]; rfl
    · simp only [rule21_varying] at hc hF
      read_rule at hc hF
      exact ⟨hc, hF.mono fun v h => h.2⟩

theorem rule22_varying_v2fractional_real : CRule.HoldsFX rule22_varying.heads rule22_varying .real := by
  refine holdsFX_subst_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22_varying.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.realWith E
    intro env hc ⟨t, hF⟩
    have hc := L.conds hc
    replace hF := hF.mono fun v h => (L.read _ _).2.1 h
    simp only [definedF_cutAway_real, List.mem_singleton, forall_eq]
    simp only [(L.read _ _).2, (L.read _ _).1]
    simp only [rule22_varying] at hc hF ⊢
    read_rule at hc hF ⊢
    generalize env "g" = g, env "i" = i, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "c" = c, env "n" = n, env "m" = m at hc hF ⊢
    obtain ⟨he, hi, ⟨k, hk⟩, hm, f0, c0⟩ := hc
    have i0 : i * c⁻¹ ≠ 0 := by
      have := L.pow.ne_zero _ _ hF.self_of_nhds.1
      refine mul_ne_zero (fun z => this ?_) (inv_ne_zero c0)
      rw [z] at hi
      have g0 : g = 0 := (mul_eq_zero.1 (by linear_combination hi : c * g = 0)).resolve_left c0
      rw [z, g0]; ring
    obtain ⟨s, hs⟩ := euler_covers (b := 0) (d := d) he f0 (.inl c0) (S := fun y => (PowerExt.realWith E).powDefined y n)
      (fun y h1 => powDefined_stable E continuousAt_id h1)
      (hF.mono fun v h => (by simpa [show ∀ x, (Interp.real.withExt E).root x 2 = √x from fun _ => rfl] using (⟨h.2.1.2, h.2.2⟩ : _ ∧ _)))
    refine ⟨s, hs.mono fun v ⟨q, k, w⟩ => ?_⟩
    simp only [zero_mul, add_zero, mul_zero] at q k w
    have w : e * v + f * √(a + c * v ^ 2) ≠ 0 := fun h => w (by linear_combination 2 * e * h)
    have r1 : (Interp.real.withExt E).rootDefined (a + c * v ^ 2) 2 := ⟨by simp [intValue?_eq], q.le⟩
    have s1 : g + i * v ^ 2 = i * c⁻¹ * (a + c * v ^ 2) := by
      field_simp; linear_combination hi
    have m1 : (PowerExt.realWith E).powDefined (g + i * v ^ 2) m := by
      rw [s1]; exact (NearLaws.realWith E).scale_mul _ _ _ (hm.imp id fun h => h.2) i0 (.inl q)
    exact ⟨⟨m1, r1, k⟩, r1, pow_pos (abs_pos.2 w) 2 |>.trans_eq (sq_abs _)⟩
  · have L := Laws.realWith E
    refine rule22_subst (Laws.realWith E) (NearLaws.realWith E) (.realWith E) (.realWith E) (fun ρ => ρ "e" * ρ "x" + ρ "f" * (Interp.real.withExt E).root (ρ "a" + ρ "c" * ρ "x" ^ 2) 2 ≠ 0) (fun ρ h => ?_) (fun ρ => ?_) fun env t hc hF => ?_
    · obtain ⟨h1, h2⟩ := (definedF_cutAway_real _ _).1 h
      have h2 := (h2 _ (List.mem_singleton.2 rfl)).2
      rw [(L.read _ _).1] at h2
      refine ⟨(L.read _ _).2.1 h1, ?_⟩
      read_rule at h2
      exact fun h => h2.ne' (by rw [h]; ring)
    · rw [evalF_cutAway, (L.read _ _).1]; rfl
    · simp only [rule22_varying] at hc hF
      read_rule at hc hF
      exact ⟨hc, hF.mono fun v h => h.2⟩

end OSR.Rubi.S1_4_3
