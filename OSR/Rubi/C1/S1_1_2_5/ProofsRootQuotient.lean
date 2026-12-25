module

public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_5.StatedRootQuotient
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalOfLinear
public import OSR.Toolkit.RootQuotient
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.2.5: the substitution of a quotient of square roots
-/

namespace OSR.Rubi.S1_1_2_5

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real := by
  refine ⟨by simp [Supported, rule33.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule33] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.square_ne (hF.mono fun v h => h.1.1.1) n1
  have hC := O.square_ne (hF.mono fun v h => h.1.1.2) n2
  have hE := O.square_ne (hF.mono fun v h => h.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v ^ 2) 2 = (Interp.real.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v ^ 2) 2 = (Interp.real.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v ^ 2) 2 = (Interp.real.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (Interp.real.withExt E).root (c + d * v ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (Interp.real.withExt E).root (e + f * v ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := (c * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact inv_ne_zero (mul_ne_zero n2 n3)) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(Interp.real.withExt E).root (c + d * t ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (Interp.real.withExt E).root (e + f * t ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.real.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2

theorem rule33_off_cut_v2fractional_complex : CRule.HoldsFX rule33_off_cut.heads rule33_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule33_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule33_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (h.1.1.1)) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (varies_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (h.1.1.1)) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (varies_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule33_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.square_ne (hF.mono fun v h => h.1.1.1.1) n1
  have hC := O.square_ne (hF.mono fun v h => h.1.1.1.2) n2
  have hE := O.square_ne (hF.mono fun v h => h.1.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = (Interp.complex.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = (Interp.complex.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = (Interp.complex.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (Interp.complex.withExt E).root (c + d * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (Interp.complex.withExt E).root (e + f * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := (c * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact inv_ne_zero (mul_ne_zero n2 n3)) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(Interp.complex.withExt E).root (c + d * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (Interp.complex.withExt E).root (e + f * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.complex.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real := by
  refine ⟨by simp [Supported, rule34.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule34] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.square_ne (hF.mono fun v h => h.1) n1
  have hC := O.square_ne (hF.mono fun v h => h.2.1.1) n2
  have hE := O.square_ne (hF.mono fun v h => h.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v ^ 2) 2 = (Interp.real.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v ^ 2) 2 = (Interp.real.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v ^ 2) 2 = (Interp.real.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => a * (Interp.real.withExt E).root (c + d * v ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (Interp.real.withExt E).root (e + f * v ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := a ^ 2 * (c * e)⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (pow_ne_zero 2 n1) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨a * (Interp.real.withExt E).root (c + d * t ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (Interp.real.withExt E).root (e + f * t ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.real.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  have sl : 1 + -1 * b * (v ^ 2 * (a + b * v ^ 2)⁻¹) = a * (a + b * v ^ 2)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero n1 (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2 + c * R1 ^ 2 * a2

theorem rule34_off_cut_v2fractional_complex : CRule.HoldsFX rule34_off_cut.heads rule34_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule34_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule34_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (h.1)) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (varies_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (h.1)) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (varies_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule34_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.square_ne (hF.mono fun v h => h.1.1) n1
  have hC := O.square_ne (hF.mono fun v h => h.1.2.1.1) n2
  have hE := O.square_ne (hF.mono fun v h => h.1.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = (Interp.complex.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = (Interp.complex.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = (Interp.complex.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => a * (Interp.complex.withExt E).root (c + d * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (c * (Interp.complex.withExt E).root (e + f * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := a ^ 2 * (c * e)⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n2 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (pow_ne_zero 2 n1) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨a * (Interp.complex.withExt E).root (c + d * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (c * (Interp.complex.withExt E).root (e + f * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.complex.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  have sl : 1 + -1 * b * (v ^ 2 * (a + b * v ^ 2)⁻¹) = a * (a + b * v ^ 2)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero n1 (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    linear_combination z1 - a * c2 + c * R1 ^ 2 * a2

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real := by
  refine ⟨by simp [Supported, rule35.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule35] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.square_ne (hF.mono fun v h => (L.three_half_power h.2.1.1).1) n1
  have hC := O.square_ne (hF.mono fun v h => h.1) n2
  have hE := O.square_ne (hF.mono fun v h => h.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v ^ 2) 2 = (Interp.real.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v ^ 2) 2 = (Interp.real.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v ^ 2) 2 = (Interp.real.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (Interp.real.withExt E).root (c + d * v ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (a * (Interp.real.withExt E).root (e + f * v ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := c * (a ^ 2 * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero n2 (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(Interp.real.withExt E).root (c + d * t ^ 2) 2 * (Interp.real.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (a * (Interp.real.withExt E).root (e + f * t ^ 2) 2 * (Interp.real.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.real.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.real.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.three_half_power hv.2.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    done

theorem rule35_off_cut_v2fractional_complex : CRule.HoldsFX rule35_off_cut.heads rule35_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule35_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule35_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (L.three_half_power h.2.1.1).1) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := c) (p := -1 * (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1) (varies_square t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).square_ne (hF.mono fun v h => (L.three_half_power h.2.1.1).1) n1
      have := varies_ratio_or_one (s := fun v => v ^ 2) (k := a) (m := e) (p := -1 * (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1) (varies_square t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (by simpa using n1)
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [rule35_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.square_ne (hF.mono fun v h => (L.three_half_power h.1.2.1.1).1) n1
  have hC := O.square_ne (hF.mono fun v h => h.1.1) n2
  have hE := O.square_ne (hF.mono fun v h => h.1.2.1.2) n3
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 ∧ a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 ∧ a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have c1 := L.root_continuous (u := fun v => a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = (Interp.complex.withExt E).root (a + b * v ^ 2) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = (Interp.complex.withExt E).root (c + d * v ^ 2) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = (Interp.complex.withExt E).root (e + f * v ^ 2) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => (Interp.complex.withExt E).root (c + d * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 * (a * (Interp.complex.withExt E).root (e + f * v ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2)⁻¹) (t := t)
      (K := c * (a ^ 2 * e)⁻¹) ((cC.mul c2).mul (((continuousAt_const.mul cE).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sE.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero n2 (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2] with v hv hA hC hE sA sC sE q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v ^ 2) = A at A0 ⊢
    generalize (c + d * v ^ 2) = C at C0 ⊢
    generalize (e + f * v ^ 2) = E at E0 ⊢
    field_simp
    try ring)
  refine ⟨(Interp.complex.withExt E).root (c + d * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) 2 * (a * (Interp.complex.withExt E).root (e + f * t ^ 2) 2 * (Interp.complex.withExt E).root (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹) 2)⁻¹, fun v => a * ((a + b * v ^ 2) * (Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, sA, sC, sE, q1, q2, hκ] with v hv hA hC hE sA sC sE q1 q2 hκ
  have y2 : (v * ((Interp.complex.withExt E).root (a + b * v ^ 2) 2)⁻¹) ^ 2 = v ^ 2 * (a + b * v ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  have dy := over_root_deriv (r := fun v => (Interp.complex.withExt E).root (a + b * v ^ 2) 2) sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have t1 : 1 + -1 * (b * c + -1 * a * d) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * c⁻¹ = a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * e + -1 * a * f) * (v ^ 2 * (a + b * v ^ 2)⁻¹) * e⁻¹ = a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹ := one_add_ratio n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.three_half_power hv.1.2.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero n1 (inv_ne_zero (mul_ne_zero A0 a0))
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, rA, rC, rE, a0, c0, e0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root (a * (c + d * v ^ 2) * (c * (a + b * v ^ 2))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root (a * (e + f * v ^ 2) * (e * (a + b * v ^ 2))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v ^ 2) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v ^ 2) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v ^ 2) 2 = RE at e0 e2 ⊢
    generalize (a + b * v ^ 2) = A at *
    field_simp
    done

end OSR.Rubi.S1_1_2_5
