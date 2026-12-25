module

public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.C1.S1_1_1_4.StatedRootQuotient
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.QuotientByRoot
public import OSR.Toolkit.ReciprocalOfLinear
public import OSR.Toolkit.RootQuotient
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.1.4: the substitution of a quotient of square roots
-/

namespace OSR.Rubi.S1_1_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem listRule25_v2fractional_real : CRule.HoldsFX listRule25.heads listRule25 .real := by
  refine ⟨by simp [Supported, listRule25.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [listRule25] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.linear_ne (hF.mono fun v h => h.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.2.1.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.2.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.2.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hE, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v) 2 = (Interp.real.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v) 2 = (Interp.real.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v) 2 = (Interp.real.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.real.withExt E).root (g + h * v) 2 = (Interp.real.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (a + b * v) * (Interp.real.withExt E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 * (Interp.real.withExt E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((Interp.real.withExt E).root (c + d * v) 2 * (Interp.real.withExt E).root (e + f * v) 2)⁻¹) (t := t)
      (K := 4 * (b * g + -1 * a * h) ^ 2 * ((d * g + -1 * c * h) * (f * g + -1 * e * h))⁻¹) ((((continuousAt_const.mul kA).mul c1).mul c2).mul ((cC.mul cE).inv₀ (mul_ne_zero sC.self_of_nhds.1 sE.self_of_nhds.1)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n1)) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * g + -1 * a * h) = N1 at n1 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (a + b * t) * (Interp.real.withExt E).root ((b * g + -1 * a * h) * (c + d * t) * ((d * g + -1 * c * h) * (a + b * t))⁻¹) 2 * (Interp.real.withExt E).root ((b * g + -1 * a * h) * (e + f * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((Interp.real.withExt E).root (c + d * t) 2 * (Interp.real.withExt E).root (e + f * t) 2)⁻¹, fun v => (h * (a + b * v) - (g + h * v) * b) * (2 * (a + b * v) * (Interp.real.withExt E).root (a + b * v) 2 * (Interp.real.withExt E).root (g + h * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.real.withExt E).root (g + h * v) 2 * ((Interp.real.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (g + h * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sG.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.real.withExt E).root (g + h * v) 2) (rD := fun v => (Interp.real.withExt E).root (a + b * v) 2) sG sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (h * (a + b * v) - (g + h * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((g + h * v) * (a + b * v)⁻¹) * (d * g + -1 * c * h)⁻¹ = (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + (b * e + -1 * a * f) * ((g + h * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  have sl : h + -1 * b * ((g + h * v) * (a + b * v)⁻¹) = (h * (a + b * v) - (g + h * v) * b) * (a + b * v)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero dn (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) g0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.real.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (h * (a + b * v) - (g + h * v) * b) = -1 * (b * g + -1 * a * h) := by ring
    rw [dk]
    generalize (b * g + -1 * a * h) = N1 at n1 z1 z2 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination a2

theorem listRule25_off_cut_v2fractional_complex : CRule.HoldsFX listRule25_off_cut.heads listRule25_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule25_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule25_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (h.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (b * g + -1 * a * h)) (m := (d * g + -1 * c * h)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := g) (x₁ := h) (Varies.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (h.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (b * g + -1 * a * h)) (m := (f * g + -1 * e * h)) (p := (b * e + -1 * a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := g) (x₁ := h) (Varies.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [listRule25_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.linear_ne (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.1.2.1.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.1.2.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.1.2.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kE).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v) 2 = (Interp.complex.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v) 2 = (Interp.complex.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v) 2 = (Interp.complex.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.complex.withExt E).root (g + h * v) 2 = (Interp.complex.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (a + b * v) * (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 * (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((Interp.complex.withExt E).root (c + d * v) 2 * (Interp.complex.withExt E).root (e + f * v) 2)⁻¹) (t := t)
      (K := 4 * (b * g + -1 * a * h) ^ 2 * ((d * g + -1 * c * h) * (f * g + -1 * e * h))⁻¹) ((((continuousAt_const.mul kA).mul c1).mul c2).mul ((cC.mul cE).inv₀ (mul_ne_zero sC.self_of_nhds.1 sE.self_of_nhds.1)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 n1)) (inv_ne_zero (mul_ne_zero n2 n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * g + -1 * a * h) = N1 at n1 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (a + b * t) * (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (c + d * t) * ((d * g + -1 * c * h) * (a + b * t))⁻¹) 2 * (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (e + f * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((Interp.complex.withExt E).root (c + d * t) 2 * (Interp.complex.withExt E).root (e + f * t) 2)⁻¹, fun v => (h * (a + b * v) - (g + h * v) * b) * (2 * (a + b * v) * (Interp.complex.withExt E).root (a + b * v) 2 * (Interp.complex.withExt E).root (g + h * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.complex.withExt E).root (g + h * v) 2 * ((Interp.complex.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (g + h * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sG.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.complex.withExt E).root (g + h * v) 2) (rD := fun v => (Interp.complex.withExt E).root (a + b * v) 2) sG sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (h * (a + b * v) - (g + h * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((g + h * v) * (a + b * v)⁻¹) * (d * g + -1 * c * h)⁻¹ = (b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + (b * e + -1 * a * f) * ((g + h * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  have sl : h + -1 * b * ((g + h * v) * (a + b * v)⁻¹) = (h * (a + b * v) - (g + h * v) * b) * (a + b * v)⁻¹ := by field_simp; ring
  have sn := mul_ne_zero dn (inv_ne_zero A0)
  simp only [y2, t1, t2, sl]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) g0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, sn, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (c + d * v) * ((d * g + -1 * c * h) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root ((b * g + -1 * a * h) * (e + f * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.complex.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (h * (a + b * v) - (g + h * v) * b) = -1 * (b * g + -1 * a * h) := by ring
    rw [dk]
    generalize (b * g + -1 * a * h) = N1 at n1 z1 z2 ⊢
    generalize (d * g + -1 * c * h) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination a2

theorem listRule30_v2fractional_real : CRule.HoldsFX listRule30.heads listRule30 .real := by
  refine ⟨by simp [Supported, listRule30.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [listRule30] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.linear_ne (hF.mono fun v h => h.1.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.1.1.1.2) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hG, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v) 2 = (Interp.real.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v) 2 = (Interp.real.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v) 2 = (Interp.real.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.real.withExt E).root (g + h * v) 2 = (Interp.real.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (Interp.real.withExt E).root (g + h * v) 2 * (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 * ((f * g + -1 * e * h) * (Interp.real.withExt E).root (c + d * v) 2 * (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * ((f * g + -1 * e * h) * (d * e + -1 * c * f))⁻¹) (((continuousAt_const.mul cG).mul c1).mul (((continuousAt_const.mul cC).mul c2).inv₀ (mul_ne_zero (mul_ne_zero n3 sC.self_of_nhds.1) q2.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero n3 n2))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (Interp.real.withExt E).root (g + h * t) 2 * (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2 * ((f * g + -1 * e * h) * (Interp.real.withExt E).root (c + d * t) 2 * (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (Interp.real.withExt E).root (a + b * v) 2 * (Interp.real.withExt E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.real.withExt E).root (e + f * v) 2 * ((Interp.real.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.real.withExt E).root (e + f * v) 2) (rD := fun v => (Interp.real.withExt E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.real.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination z2 + N1 * g2

theorem listRule30_off_cut_v2fractional_complex : CRule.HoldsFX listRule30_off_cut.heads listRule30_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule30_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule30_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (h.1.1.1.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (b * e + -1 * a * f)) (m := (d * e + -1 * c * f)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := e) (x₁ := f) (Varies.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (h.1.1.1.1)) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (-1 * (b * e + -1 * a * f))) (m := (f * g + -1 * e * h)) (p := -1 * (b * g + -1 * a * h)) (a := a) (b := b) (c := g) (d := h) (x₀ := e) (x₁ := f) (Varies.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [listRule30_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.linear_ne (hF.mono fun v h => h.1.1.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.1.1.1.1.2) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.1.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v) 2 = (Interp.complex.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v) 2 = (Interp.complex.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v) 2 = (Interp.complex.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.complex.withExt E).root (g + h * v) 2 = (Interp.complex.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => 2 * (Interp.complex.withExt E).root (g + h * v) 2 * (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 * ((f * g + -1 * e * h) * (Interp.complex.withExt E).root (c + d * v) 2 * (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * ((f * g + -1 * e * h) * (d * e + -1 * c * f))⁻¹) (((continuousAt_const.mul cG).mul c1).mul (((continuousAt_const.mul cC).mul c2).inv₀ (mul_ne_zero (mul_ne_zero n3 sC.self_of_nhds.1) q2.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (by norm_num) (inv_ne_zero (mul_ne_zero n3 n2))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨2 * (Interp.complex.withExt E).root (g + h * t) 2 * (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2 * ((f * g + -1 * e * h) * (Interp.complex.withExt E).root (c + d * t) 2 * (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (Interp.complex.withExt E).root (a + b * v) 2 * (Interp.complex.withExt E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.complex.withExt E).root (e + f * v) 2 * ((Interp.complex.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.complex.withExt E).root (e + f * v) 2) (rD := fun v => (Interp.complex.withExt E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, one_mul]
  · rw [← hκ]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.complex.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    linear_combination z2 + N1 * g2

theorem listRule36_v2fractional_real : CRule.HoldsFX listRule36.heads listRule36 .real := by
  refine ⟨by simp [Supported, listRule36.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).subst_local (fun _ => True) (by decide) (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩)
    (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [listRule36] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  have n1 := left_ne_zero_of_mul hc.1.ne'
  have n2 := right_ne_zero_of_mul hc.1.ne'
  have n3 := right_ne_zero_of_mul hc.2.ne'
  obtain ⟨p1, p2⟩ := hc
  have O := NearLaws.realWith E
  have hA := O.linear_ne (hF.mono fun v h => (L.three_half_power h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.2.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.2.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hC, hA] with v h1 h2
    exact radicand_pos p1 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := by
    filter_upwards [hG, hA] with v h1 h2
    exact radicand_pos p2 (root_pos h1.2.1 h1.2.2) (root_pos h2.2.1 h2.2.2)
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.real.withExt E).root (a + b * v) 2 = (Interp.real.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.real.withExt E).root (c + d * v) 2 = (Interp.real.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.real.withExt E).root (e + f * v) 2 = (Interp.real.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.real.withExt E).root (g + h * v) 2 = (Interp.real.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (Interp.real.withExt E).root (c + d * v) 2 * (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((b * e + -1 * a * f) * (Interp.real.withExt E).root (g + h * v) 2 * (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * (d * e + -1 * c * f) * ((b * e + -1 * a * f) ^ 2 * (f * g + -1 * e * h))⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cG).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sG.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨-2 * (Interp.real.withExt E).root (c + d * t) 2 * (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((b * e + -1 * a * f) * (Interp.real.withExt E).root (g + h * t) 2 * (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (Interp.real.withExt E).root (a + b * v) 2 * (Interp.real.withExt E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.real.withExt E).root (e + f * v) 2 * ((Interp.real.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.real.withExt E).root (e + f * v) 2) (rD := fun v => (Interp.real.withExt E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.three_half_power hv.2.1.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.real.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.real.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.real.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.real.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.real.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.real.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    done

theorem listRule36_off_cut_v2fractional_complex : CRule.HoldsFX listRule36_off_cut.heads listRule36_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule36_off_cut.heads]) (fun E => ?_) fun E => ?_
  · have L := Laws.complexWith E
    refine cutThin_mixed_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule36_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (L.three_half_power h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (b * e + -1 * a * f)) (m := (d * e + -1 * c * f)) (p := (b * c + -1 * a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := e) (x₁ := f) (Varies.var t) n2
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
    · obtain ⟨n1, n2, n3⟩ := hc
      have hA := (NearLaws.complexWith E).linear_ne (hF.mono fun v h => (L.three_half_power h.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
      have := varies_ratio_or_one (s := fun v => v) (k := (-1 * (b * e + -1 * a * f))) (m := (f * g + -1 * e * h)) (p := -1 * (b * g + -1 * a * h)) (a := a) (b := b) (c := g) (d := h) (x₀ := e) (x₁ := f) (Varies.var t) n3
        (hA.mono fun v h => h.2.2) (by ring) (by ring) (fun z => n1 (by linear_combination -z))
      exact ⟨this.1, this.2⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  simp only [listRule36_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨n1, n2, n3⟩ := hc
  have O := NearLaws.complexWith E
  have hA := O.linear_ne (hF.mono fun v h => (L.three_half_power h.1.2.1.1.1).1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hC := O.linear_ne (hF.mono fun v h => h.1.1) (by by_contra z; push Not at z; exact n2 (by rw [z.1, z.2]; ring))
  have hE := O.linear_ne (hF.mono fun v h => h.1.2.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hG := O.linear_ne (hF.mono fun v h => h.1.2.1.2) (by by_contra z; push Not at z; exact n3 (by rw [z.1, z.2]; ring))
  have q1 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 ∧ (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.1, Complex.slitPlane_ne_zero h.2.1⟩
  have q2 : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).rootDefined ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 ∧ (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ ≠ 0 := hF.mono fun v h =>
    ⟨root_defined_slit E h.2.2, Complex.slitPlane_ne_zero h.2.2⟩
  have kA := (hA.self_of_nhds.1).hasDerivAt.continuousAt
  have sA := L.root_near hA
  have kC := (hC.self_of_nhds.1).hasDerivAt.continuousAt
  have sC := L.root_near hC
  have kE := (hE.self_of_nhds.1).hasDerivAt.continuousAt
  have sE := L.root_near hE
  have kG := (hG.self_of_nhds.1).hasDerivAt.continuousAt
  have sG := L.root_near hG
  have c1 := L.root_continuous (u := fun v => (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) ((continuousAt_const.mul kC).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n2 hA.self_of_nhds.2.2))) q1.self_of_nhds
  replace q1 := q1.mono fun v h => L.root_facts h
  have c2 := L.root_continuous (u := fun v => (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) ((continuousAt_const.mul kG).mul ((continuousAt_const.mul kA).inv₀ (mul_ne_zero n3 hA.self_of_nhds.2.2))) q2.self_of_nhds
  replace q2 := q2.mono fun v h => L.root_facts h
  have cA := sA.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eA : ∀ v, (Interp.complex.withExt E).root (a + b * v) 2 = (Interp.complex.withExt E).root (a + b * v) 2 := fun _ => rfl
  have cC := sC.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eC : ∀ v, (Interp.complex.withExt E).root (c + d * v) 2 = (Interp.complex.withExt E).root (c + d * v) 2 := fun _ => rfl
  have cE := sE.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eE : ∀ v, (Interp.complex.withExt E).root (e + f * v) 2 = (Interp.complex.withExt E).root (e + f * v) 2 := fun _ => rfl
  have cG := sG.self_of_nhds.2.2.hasDerivAt.continuousAt
  have eG : ∀ v, (Interp.complex.withExt E).root (g + h * v) 2 = (Interp.complex.withExt E).root (g + h * v) 2 := fun _ => rfl
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (Interp.complex.withExt E).root (c + d * v) 2 * (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 * ((b * e + -1 * a * f) * (Interp.complex.withExt E).root (g + h * v) 2 * (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2)⁻¹) (t := t)
      (K := -4 * (d * e + -1 * c * f) * ((b * e + -1 * a * f) ^ 2 * (f * g + -1 * e * h))⁻¹) (((continuousAt_const.mul cC).mul c2).mul (((continuousAt_const.mul cG).mul c1).inv₀ (mul_ne_zero (mul_ne_zero n1 sG.self_of_nhds.1) q1.self_of_nhds.2.2.2)))
      (by exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 n1) n3))) (by
    filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2] with v hv hA hC hE hG sA sC sE sG q1 q2
    obtain ⟨-, -, A0⟩ := hA
    obtain ⟨-, -, C0⟩ := hC
    obtain ⟨-, -, E0⟩ := hE
    obtain ⟨-, -, G0⟩ := hG
    simp only [mul_pow, inv_pow, sA.2.1, sC.2.1, sE.2.1, sG.2.1, q1.2.2.1, q2.2.2.1]
    generalize (a + b * v) = A at A0 ⊢
    generalize (c + d * v) = C at C0 ⊢
    generalize (e + f * v) = E at E0 ⊢
    generalize (g + h * v) = G at G0 ⊢
    generalize (b * e + -1 * a * f) = N1 at n1 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 ⊢
    field_simp
    try ring)
  refine ⟨-2 * (Interp.complex.withExt E).root (c + d * t) 2 * (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * t) * ((f * g + -1 * e * h) * (a + b * t))⁻¹) 2 * ((b * e + -1 * a * f) * (Interp.complex.withExt E).root (g + h * t) 2 * (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * t) * ((d * e + -1 * c * f) * (a + b * t))⁻¹) 2)⁻¹, fun v => (f * (a + b * v) - (e + f * v) * b) * (2 * (a + b * v) * (Interp.complex.withExt E).root (a + b * v) 2 * (Interp.complex.withExt E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hA, hC, hE, hG, sA, sC, sE, sG, q1, q2, hκ] with v hv hA hC hE hG sA sC sE sG q1 q2 hκ
  have y2 : ((Interp.complex.withExt E).root (e + f * v) 2 * ((Interp.complex.withExt E).root (a + b * v) 2)⁻¹) ^ 2 = (e + f * v) * (a + b * v)⁻¹ := by
    rw [mul_pow, inv_pow, sE.2.1, sA.2.1]
  obtain ⟨-, rA, A0⟩ := hA
  obtain ⟨-, rC, C0⟩ := hC
  obtain ⟨-, rE, E0⟩ := hE
  obtain ⟨-, rG, G0⟩ := hG
  have dy := quotient_of_roots (rN := fun v => (Interp.complex.withExt E).root (e + f * v) 2) (rD := fun v => (Interp.complex.withExt E).root (a + b * v) 2) sE sA
  obtain ⟨a0, a2, -⟩ := sA
  obtain ⟨c0, c2, -⟩ := sC
  obtain ⟨e0, e2, -⟩ := sE
  obtain ⟨g0, g2, -⟩ := sG
  obtain ⟨d1, -, z1, r1⟩ := q1
  obtain ⟨d2, -, z2, r2⟩ := q2
  have dn : (f * (a + b * v) - (e + f * v) * b) ≠ 0 := by
    intro z
    exact n1 (by linear_combination -z)
  have t1 : 1 + (b * c + -1 * a * d) * ((e + f * v) * (a + b * v)⁻¹) * (d * e + -1 * c * f)⁻¹ = (b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹ := one_add_ratio n2 A0 (by ring)
  have t2 : 1 + -1 * (b * g + -1 * a * h) * ((e + f * v) * (a + b * v)⁻¹) * (f * g + -1 * e * h)⁻¹ = (-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹ := one_add_ratio n3 A0 (by ring)
  obtain ⟨-, p3, p4, p5⟩ := L.three_half_power hv.1.2.1.1.1
  simp only [y2, t1, t2]
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5]
  · exact mul_ne_zero (dn) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero A0) a0) e0))
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, neg_ne_zero, one_ne_zero]
  · simp only [n1, n2, n3, A0, C0, E0, G0, rA, rC, rE, rG, a0, c0, e0, g0, d1, d2, r1, r2, mul_eq_zero, inv_eq_zero, neg_eq_zero, or_false, not_false_eq_true, and_self, true_and, and_true, p3, p5, one_mul]
  · rw [← hκ, p4]
    replace z1 := ratio_mul n2 A0 z1
    replace z2 := ratio_mul n3 A0 z2
    generalize (Interp.complex.withExt E).root ((b * e + -1 * a * f) * (c + d * v) * ((d * e + -1 * c * f) * (a + b * v))⁻¹) 2 = R1 at z1 r1 ⊢
    generalize (Interp.complex.withExt E).root ((-1 * (b * e + -1 * a * f)) * (g + h * v) * ((f * g + -1 * e * h) * (a + b * v))⁻¹) 2 = R2 at z2 r2 ⊢
    generalize (Interp.complex.withExt E).root (a + b * v) 2 = RA at a0 a2 ⊢
    generalize (Interp.complex.withExt E).root (c + d * v) 2 = RC at c0 c2 ⊢
    generalize (Interp.complex.withExt E).root (e + f * v) 2 = RE at e0 e2 ⊢
    generalize (Interp.complex.withExt E).root (g + h * v) 2 = RG at g0 g2 ⊢
    have dk : (f * (a + b * v) - (e + f * v) * b) = -1 * (b * e + -1 * a * f) := by ring
    rw [dk]
    generalize (b * e + -1 * a * f) = N1 at n1 z1 z2 ⊢
    generalize (d * e + -1 * c * f) = N2 at n2 z1 ⊢
    generalize (f * g + -1 * e * h) = N3 at n3 z2 ⊢
    generalize (a + b * v) = A at *
    field_simp
    done

end OSR.Rubi.S1_1_1_4
