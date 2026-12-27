module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.TwoLocalFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rationalization with an integral exponent of the scaled variable, excluding the new pole. -/
def rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent : CalculusRule := { rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent"
  conditions := rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions ++ [.int (.var "n")]
  excluded := [.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x"))]
  description := "Rationalized expansion with an integral scale exponent, away from the new pole" }

def rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent.heads : List HeadSemantics := []

/-- Instance: `a = c = g = e = n = 1`, `d = 2`, `p = 1/3`, at `x = -1`. -/
theorem rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent.heads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion, undefinedAtZerosOf]
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, L.reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hF => ?_⟩
  · intro env hc t _ z hz
    obtain rfl := List.mem_singleton.1 hz
    have h0 : env "e" ≠ 0 := by
      have hh := hc (.ne (.var "e") (.int 0)) (by simp)
      read_rule at hh
      exact hh
    refine (eventually_ne_zero_linear (env "d") (b := -1 * env "e") (mul_ne_zero (by norm_num) h0) t).mono fun x hx => ?_
    read_rule
    exact hx
  simp only [List.cons_append, List.nil_append] at hc
  read_rule at hc hF ⊢
  generalize env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at hc hF ⊢
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  let ω : ℂ := g ^ j
  refine ⟨d * ω, -1 * e * ω, .of_forall fun x h => ?_⟩
  let P := PowerExtension.complexWithHeads E
  have hU : P.powDefined (g * x) (j : ℂ) := by casesm* _ ∧ _; assumption
  have x0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  have hm := L.pow.int_defined x j x0
  have hmEq : (PowerExtension.complexWithHeads E).pow (g * x) (j : ℂ) = ω * (PowerExtension.complexWithHeads E).pow x (j : ℂ) := by
    simp only [L.pow.pow_int, ω, mul_zpow]
  have hM := L.alg.ne_zero _ _ hm
  have hs := L.pow.defined_add_one hm
  have he := L.pow.pow_add_one (j : ℂ) x0
  have ha : d + e * x ≠ 0 := by casesm* _ ∧ _; assumption
  have hb : d + -1 * e * x ≠ 0 := by casesm* _ ∧ _; assumption
  have den : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) := by ring
  have hden := den.symm ▸ mul_ne_zero hb ha
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [h, hs, hden, hm, and_self, or_true, not_false_eq_true]
  · simp only [h, hm, hM, and_self, not_false_eq_true]
  · rw [hmEq]; field_simp
  · rw [hmEq]; field_simp
  · simp only [hmEq, he, den]
    simp only [zero_div, add_zero]
    generalize eA : d + e * x = A at ha ⊢
    generalize eB : d + -1 * e * x = B at hb ⊢
    field_simp
    rw [← eB]
    ring

/-- Rationalization off the cut of `x`, excluding the new pole. -/
def rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts : CalculusRule := { rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts"
  offCutComplex := [.var "x"]
  excluded := [.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x"))]
  description := "Rationalized expansion away from the cut and the new pole" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent.heads

/-- Instance: `a = c = g = e = n = 1`, `d = 2`, `p = 1/3`, at `x = 1`. -/
theorem rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts.heads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts.heads, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionIntegralScaleExponent.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion, undefinedAtZerosOf]
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, ?_, L.reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hF => ?_⟩
  · exact branchCutsAreThin_of_varying_bases fun _ _ t _ _ z hz => by
      obtain rfl := List.mem_singleton.1 hz
      exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩
  · intro env hc t _ z hz
    obtain rfl := List.mem_singleton.1 hz
    have h0 : env "e" ≠ 0 := by
      have hh := hc (.ne (.var "e") (.int 0)) (by simp)
      read_rule at hh
      exact hh
    refine (eventually_ne_zero_linear (env "d") (b := -1 * env "e") (mul_ne_zero (by norm_num) h0) t).mono fun x hx => ?_
    read_rule
    exact hx
  have cut (x : ℂ) (hx : TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x)
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion.body [.var "x"]) [.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x"))])) :
      x ∈ Complex.slitPlane := by
    have hh := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hx)
    exact (termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ _ hh.1).2
  have hcut := cut t hF
  simp only [rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion, undefinedAtZerosOf, undefinedOnBranchCutsOf] at cut hF ⊢
  read_rule at hc cut hF ⊢
  generalize env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at hc cut hF ⊢
  casesm* _ ∧ _
  have hg : g ≠ 0 := by assumption
  have hU : (PowerExtension.complexWithHeads E).powDefined (g * t) n := by assumption
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E continuousAt_id hg
    (u := fun x => g * x) (v := fun x => x) (m := n) (x := t)
    ((Filter.Eventually.of_forall fun _ => rfl).and ((L.eventually_powDefined (continuousAt_const.mul continuousAt_id) hU).and
      (continuousAt_id.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hcut))))
  refine ⟨d * ω, -1 * e * ω, hω.mono fun x ⟨x0, hm, hmEq⟩ h => ?_⟩
  have hM := L.alg.ne_zero _ _ hm
  have hs := L.pow.defined_add_one hm
  have he := L.pow.pow_add_one n x0
  have ha : d + e * x ≠ 0 := by casesm* _ ∧ _; assumption
  have hb : d + -1 * e * x ≠ 0 := by casesm* _ ∧ _; assumption
  have den : d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) := by ring
  have hden := den.symm ▸ mul_ne_zero hb ha
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [h, hs, hden, hm, and_self, or_true, not_false_eq_true]
  · simp only [h, hm, hM, and_self, not_false_eq_true]
  · rw [hmEq]; field_simp
  · rw [hmEq]; field_simp
  · simp only [hmEq, he, den, zero_mul, zero_add, add_zero, zero_div]
    generalize eA : d + e * x = A at ha ⊢
    generalize eB : d + -1 * e * x = B at hb ⊢
    field_simp
    rw [← eB]
    ring

end OSR.Rubi
