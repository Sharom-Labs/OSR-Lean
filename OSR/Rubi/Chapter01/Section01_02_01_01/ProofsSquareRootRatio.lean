module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedSquareRootRatio
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.1: substitutions of a root off the branch cut
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_square_linear hc⟩
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_of_quadratic hc fun v => rfl⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_01Rule022QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨C, y', h⟩ := exists_quadratic_root_substitution_complex E (p := p) (k := 4) (κ := 4) (by norm_num) (by norm_num) (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * 4⁻¹) ^ 4 = (b + 2 * c * v) ^ 2 := by rw [h8]; ring
  simp only [e]
  exact ⟨⟨.inr h1, h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, ⟨.inr h7, h4, h9⟩, h10⟩

theorem rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts.heads]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_square_linear hc⟩
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_of_quadratic hc fun v => rfl⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_01Rule023QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨C, y', h⟩ := exists_quadratic_root_substitution_complex E (p := p) (k := 3) (κ := 3) (by norm_num) (by norm_num) (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * 3⁻¹) ^ 3 = (b + 2 * c * v) ^ 2 := by rw [h8]; ring
  simp only [e]
  exact ⟨⟨.inr h1, h2, h3⟩, ⟨⟨h4, h5⟩, h6⟩, ⟨.inr h7, h4, h9⟩, h10⟩

theorem rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts.heads rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts.heads, Heads.denominator]) (fun E => ?_) fun E hE => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_square_linear hc.2⟩
    · exact ⟨.of_forall fun v => trivial, hasNonzeroDerivativeNear_of_quadratic hc.2 fun v => rfl⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor _ (by decide) (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨⟨q, rfl⟩, c0⟩ := hc
  obtain ⟨n1, n2⟩ : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] ∧
      (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"rubi1", "Denominator"⟩ [(q : ℂ)] = q.den := by
    obtain ⟨h₁, h₂⟩ := hE Heads.denominator (by simp [rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitutionAwayFromBranchCuts.heads]) _ rfl [(q : ℂ)]
    exact ⟨h₂.2 ⟨q, rfl⟩, h₁.trans (by simp [Heads.ratValue?_cast])⟩
  simp only [n1, n2] at hF ⊢
  have k0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  obtain ⟨C, y', h⟩ := exists_quadratic_root_substitution_complex E (p := q) (k := q.den) (κ := q.den) q.den_ne_zero rfl (hF.mono fun v h => ⟨h.2.2, h.2.1⟩)
  refine ⟨C, y', h.mono fun v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_⟩
  have h8' : (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) = a + b * v + c * v ^ 2 := by
    refine Eq.trans ?_ h8
    simpa only [Int.cast_natCast, zpow_natCast] using L.pow.pow_int ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℤ)
  have y0 := L.alg.ne_zero _ _ h1
  have hy : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) := by
    simpa using L.pow.int_defined _ (q.den : ℤ) y0
  have e : b ^ 2 + -1 * 4 * a * c + 4 * c * (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow (a + b * v + c * v ^ 2) (1 * (q.den : ℂ)⁻¹)) (q.den : ℂ) = (b + 2 * c * v) ^ 2 := by rw [h8']; ring
  simp only [e]
  exact ⟨⟨⟨⟨trivial, k0⟩, .inr h1⟩, h2, h3⟩, ⟨⟨⟨trivial, h4⟩, h5⟩, h6⟩, ⟨⟨trivial, .inr h7⟩, ⟨⟨trivial, hy⟩, h4⟩, h9⟩, h10⟩

end OSR.Rubi
