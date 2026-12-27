module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.TwoLocalFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Split the last binomial when the exponent of the scaled variable is integral. -/
def rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent : CalculusRule := { rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion with
  id := "integration.rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent"
  conditions := rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion.conditions ++ [.int (.var "m")]
  description := "Expansion with an integral exponent of the scaled variable" }

def rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent.heads : List HeadSemantics := []

/-- Instance: `a = c = e = 2` and other parameters `1`, at `x = -1`. -/
theorem rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent.heads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion]
  have L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hF => ?_
  simp only [List.cons_append, List.nil_append] at hc
  read_rule at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p,
    env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, m = j := by assumption
  let ω : ℂ := g ^ j
  refine ⟨e, f * ω, .of_forall fun x h => ?_⟩
  have hU : (PowerExtension.complexWithHeads E).powDefined (g * x) (j : ℂ) := by casesm* _ ∧ _; assumption
  have x0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  have hm := L.pow.int_defined x j x0
  have hmEq : (PowerExtension.complexWithHeads E).pow (g * x) (j : ℂ) = ω * (PowerExtension.complexWithHeads E).pow x (j : ℂ) := by simp only [L.pow.pow_int, ω, mul_zpow]
  have hn : (PowerExtension.complexWithHeads E).powDefined x n := by casesm* _ ∧ _; assumption
  obtain ⟨hs, he⟩ := L.alg.add x (j : ℂ) n hm hn
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨?_, ?_, ⟨rfl, ?_⟩, ?_⟩
  · simp only [h, hs, and_self, or_true]
  · simp only [h, hm, hM, and_self, not_false_eq_true]
  · rw [hmEq]; field_simp
  · rw [hmEq, he]; ring

/-- Split the last binomial away from the cut of the unscaled variable. -/
def rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion with
  id := "integration.rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts"
  offCutComplex := [.var "x"]
  description := "Expansion away from the cut of the unscaled variable" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent.heads

/-- Instance: all parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts.heads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts.heads, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionIntegralScaleExponent.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionAwayFromBranchCuts, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion]
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, L.reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hF => ?_⟩
  · exact branchCutsAreThin_of_varying_bases fun _ _ t _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩
  have extract := fun x h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E
    rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion.body (.var "x") (Function.update env "x" x)
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have hEnv := fun x =>
    (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" x)
      (undefinedOnBranchCutsOf rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion.body [.var "x"])).1.symm.trans
      ((evalWithPowers_undefinedOnBranchCutsOf _ _).trans (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
  simp only [rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion] at extract hEnv
  simp only [hEnv]
  have hT := extract t hF
  read_rule at hc extract hT ⊢
  generalize env "g" = g, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p,
    env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at hc extract hT ⊢
  casesm* _ ∧ _
  have hg : g ≠ 0 := by assumption
  have hU : (PowerExtension.complexWithHeads E).powDefined (g * t) m := by assumption
  have hcut : t ∈ Complex.slitPlane := by assumption
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E continuousAt_id hg
    (u := fun x => g * x) (v := fun x => x) (m := m) (x := t)
      (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => rfl)
        ((L.eventually_powDefined (continuousAt_const.mul continuousAt_id) hU).and
          (continuousAt_id.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hcut))))
  refine ⟨e, f * ω, hω.mono fun x ⟨_, hm, hmEq⟩ h => ?_⟩
  have h := (extract x h).1
  have hn : (PowerExtension.complexWithHeads E).powDefined x n := by casesm* _ ∧ _; assumption
  obtain ⟨hs, he⟩ := L.alg.add x m n hm hn
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨?_, ?_, ⟨rfl, ?_⟩, ?_⟩
  · simp only [h, hs, and_self, or_true]
  · simp only [h, hm, hM, and_self, not_false_eq_true]
  · rw [hmEq]; field_simp
  · rw [hmEq, he]; ring

end OSR.Rubi
