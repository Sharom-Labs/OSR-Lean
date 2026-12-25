module

public import OSR.Rubi.C1.S1_2_1_1.StatedSquareRootRatio
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.1: substitutions of a root off the branch cut
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.IntegrationNum1 OSR.Toolkit Filter Topology

theorem rule22_off_cut_v2fractional_complex : CRule.HoldsFX rule22_off_cut.heads rule22_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule22_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, varies_square_linear hc⟩
    · exact ⟨.of_forall fun v => trivial, varies_of_quadratic hc fun v => rfl⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule22_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨C, y', h⟩ := quadratic_root_complex E (p := p) (k := 4) (κ := 4) (by norm_num) (by norm_num) (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * 4⁻¹) ^ 4 = (b + 2 * c * v) ^ 2 := by rw [h8]; ring
  simp only [e]
  exact ⟨⟨.inr h1, h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, ⟨.inr h7, h4, h9⟩, h10⟩

theorem rule23_off_cut_v2fractional_complex : CRule.HoldsFX rule23_off_cut.heads rule23_off_cut .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23_off_cut.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rule23_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, varies_square_linear hc⟩
    · exact ⟨.of_forall fun v => trivial, varies_of_quadratic hc fun v => rfl⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [rule23_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨C, y', h⟩ := quadratic_root_complex E (p := p) (k := 3) (κ := 3) (by norm_num) (by norm_num) (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * 3⁻¹) ^ 3 = (b + 2 * c * v) ^ 2 := by rw [h8]; ring
  simp only [e]
  exact ⟨⟨.inr h1, h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, ⟨.inr h7, h4, h9⟩, h10⟩

theorem listRule18_off_cut_v2fractional_complex : CRule.HoldsFX listRule18_off_cut.heads listRule18_off_cut .complex := by
  refine holdsFX_subst_cut_heads ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule18_off_cut.heads, Heads.denominator]) (fun E => ?_) fun E hE => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [listRule18_off_cut] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, varies_square_linear hc.2⟩
    · exact ⟨.of_forall fun v => trivial, varies_of_quadratic hc.2 fun v => rfl⟩
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  have L := Laws.complexWith E
  have Q := RootCalc.complex E
  simp only [listRule18_off_cut] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨⟨q, rfl⟩, c0⟩ := hc
  obtain ⟨n1, n2⟩ : (Interp.complex.withExt E).ext.headDefined ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] ∧
      (Interp.complex.withExt E).ext.head ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] = q.den := by
    obtain ⟨h₁, h₂⟩ := hE Heads.denominator (by simp [listRule18_off_cut.heads]) _ rfl [(q : ℂ)]
    exact ⟨h₂.2 ⟨q, rfl⟩, h₁.trans (by simp [Heads.ratValue?_cast])⟩
  simp only [n1, n2] at hF ⊢
  have k0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨C, y', h⟩ := quadratic_root_complex E (p := q) (k := q.den) (κ := q.den) q.den_ne_zero rfl (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have h8' : (PowerExt.complexWith E).pow ((PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) = a + b * v + c * v ^ 2 := by
    refine Eq.trans ?_ h8
    simpa only [Int.cast_natCast, zpow_natCast] using L.pow.pow_int ((PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℤ)
  have y0 := L.alg.ne_zero _ _ h1
  have hy : (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) := by
    simpa using L.pow.int_defined _ (q.den : ℤ) y0
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExt.complexWith E).pow ((PowerExt.complexWith E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) = (b + 2 * c * v) ^ 2 := by rw [h8']; ring
  simp only [e]
  exact ⟨⟨⟨⟨trivial, k0⟩, .inr h1⟩, h2, h3⟩, ⟨⟨⟨trivial, h4⟩, h5⟩, h6⟩, ⟨⟨trivial, .inr h7⟩, ⟨⟨trivial, hy⟩, h4⟩, h9⟩, h10⟩

end OSR.Rubi.S1_2_1_1
