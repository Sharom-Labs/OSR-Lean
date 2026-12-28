module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedCubeRoots
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.3.3: substitutions with cube and fourth roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.conditions rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.body rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.result rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.integrals
      rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  have h2 : TermIsDefined I P env (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc.2.1
  simp only [rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := InterpretationLaws.of_int_or_of_not_dvd 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3⟩ := cube_root_div_eq_substitution_integrand L h1 a0 (mul_ne_zero c0 q0) (by rw [q2]; field_simp) hF.1 hF.2
  exact ⟨⟨⟨a0, .inr q1⟩, hF.1, k1⟩, k2, ⟨⟨a0, .inr q1⟩, mul_ne_zero c0 q0⟩, k3⟩

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.heads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.heads], fun E _ => rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.heads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution.heads], fun E _ => rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.conditions rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.body rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.result rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.integrals
      rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio)) (derivative% (ruleForSubstitutedIntegrand rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  have h2 : TermIsDefined I P env (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) :=
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc.2.1
  simp only [rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio] at hc hF ⊢
  read_derived at hc hF h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF h2 ⊢
  obtain ⟨h1, -, c0⟩ := hc
  have hd := InterpretationLaws.of_int_or_of_not_dvd 1 3 (by decide) (by norm_num) h2.2
  obtain ⟨q1, q2, q0, h0, -⟩ := L.pow_eq_unit_fraction_pow_zpow (q := 3⁻¹) 3 1 1 0 hd
    (by norm_num) (by norm_num) (by norm_num)
  have a0 : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h, inv_zero])
  obtain ⟨k1, k2, k3⟩ := cube_root_div_eq_substitution_integrand L h1 a0 (mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0))
    (by rw [mul_pow, q2]; field_simp) hF.1 hF.2
  exact ⟨⟨⟨a0, .inr q1⟩, hF.1, k1⟩, k2, ⟨⟨a0, .inr q1⟩, mul_ne_zero c0 (mul_ne_zero (neg_ne_zero.2 one_ne_zero) q0)⟩, k3⟩

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.heads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.heads], fun E _ => rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.heads rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio.heads], fun E _ => rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitutionNegativeRatio_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
