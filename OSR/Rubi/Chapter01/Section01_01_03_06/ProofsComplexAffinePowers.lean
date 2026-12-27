module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRule038
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The affine substitution away from the cut of the new variable. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts"
  offCutComplex := [.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))]
  description := "Affine substitution off the cut of the new variable" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

/-- Instance: all parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts.heads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts.heads, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads, AllHeadsHaveMeaning]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc
    read_rule at hc ⊢
    have hv : env "v1" ≠ 0 := by casesm* _ ∧ _; assumption
    exact ⟨.of_forall (fun _ => trivial), ((HasNonzeroDerivativeNear.var t).const_mul hv).const_add _⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor _ (by decide)
    (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAwayFromBranchCuts, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hq : u0 * v1 = u1 * v0 := by assumption
  have hu : u1 ≠ 0 := by assumption
  have hv : v1 ≠ 0 := by assumption
  have ueq : ∀ x : ℂ, u0 + u1 * x = (u1 * v1⁻¹) * (v0 + v1 * x) := by
    intro x
    field_simp
    linear_combination hq
  have hD : ∀ x : ℂ, HasStrictDerivAt (fun y => v0 + v1 * y) v1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul v1).const_add v0
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E
    (hD t).hasDerivAt.continuousAt (mul_ne_zero hu (inv_ne_zero hv)) (m := m)
    (hF.mono fun x hx => ⟨ueq x, by simp only [hx], hx.2⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with x hx ⟨x0, hm, hmEq⟩
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨⟨hD x, hv⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [hx, hm, mul_ne_zero hv hM, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp
  · simp only [hx, hm, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp

/-- The affine substitution with an integral exponent of the linear prefactor. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent"
  conditions := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.conditions ++ [.int (.var "m")]
  description := "Affine substitution with an integral exponent of its linear prefactor" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent.heads : List HeadSemantics := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

/-- Instance: `v0 = v1 = -1`, `a = c = e = 2`, all other coefficients and exponents `1`, at `x = 0`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent.heads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent.heads, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution]
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineExponent, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hq : u0 * v1 = u1 * v0 := by assumption
  have hu : u1 ≠ 0 := by assumption
  have hv : v1 ≠ 0 := by assumption
  have ueq : ∀ x : ℂ, u0 + u1 * x = (u1 * v1⁻¹) * (v0 + v1 * x) := by
    intro x
    field_simp
    linear_combination hq
  have hD : ∀ x : ℂ, HasStrictDerivAt (fun y => v0 + v1 * y) v1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul v1).const_add v0
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, m = j := by assumption
  let ω : ℂ := (u1 * v1⁻¹) ^ j
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF] with x hx
  have hU : (PowerExtension.complexWithHeads E).powDefined (u0 + u1 * x) (j : ℂ) := by simp only [hx]
  have x0 := right_ne_zero_of_mul (ueq x ▸ L.pow.ne_zero _ _ hU)
  have hm := L.pow.int_defined _ j x0
  have hmEq : (PowerExtension.complexWithHeads E).pow (u0 + u1 * x) (j : ℂ) =
      ω * (PowerExtension.complexWithHeads E).pow (v0 + v1 * x) (j : ℂ) := by
    simp only [L.pow.pow_int, ueq, mul_zpow, ω]
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨⟨hD x, hv⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [hx, hm, mul_ne_zero hv hM, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp
  · simp only [hx, hm, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp

end OSR.Rubi
