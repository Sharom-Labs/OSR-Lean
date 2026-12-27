module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.MonomialFactorSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The monomial extraction with an integral exponent of `x` in the new integrand. -/
def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent : CalculusRule := { rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent"
  conditions := rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting.conditions ++
    [.int (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))]
  description := "Monomial power extraction with an integral result exponent" }

def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent.heads : List HeadSemantics := []

/-- Instance: `m = n = 2`, `p = q = 1/2`, `k(p) = 0`, unit coefficients, at `x = -1`. -/
theorem rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent.heads rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting]
  refine (InterpretationLaws.complexWithHeads E).reduction_holds_of_factor_derivative_zero
    (by decide) fun env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingIntegralResultExponent, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting, AllIntegrandsDefined, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hc hF ⊢
  generalize I.ext.fn "k" [p] = j at hc hF ⊢
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = (k : ℂ) := by assumption
  let U : ℂ → ℂ := fun x => b * P.pow x n
  have hn : P.powDefined t n := by assumption
  have ha : P.powDefined (e * t) m := by assumption
  have hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 e := by assumption
  obtain ⟨haC, haD, haE⟩ := O.scale e t m hscale ha
  have hU : P.powDefined (U t) p := by assumption
  obtain ⟨j, hj⟩ : ∃ j : ℤ, m + n * p = j := by assumption
  have hdj : P.powDefined t (m + n * p) := hj.symm ▸ L.pow.int_defined t j (L.pow.ne_zero _ _ hn)
  have hnp : P.powDefined t (n * p) := by
    have key := (L.alg.add t _ _ hdj (L.alg.mul_int t m (-1) haD).1).1
    convert key using 1 <;> push_cast <;> ring
  obtain ⟨b0, hD, hd, dh, he⟩ := L.hasDerivAt_monomial_factor_zero (k := k)
    (e := p + -1 * (k : ℂ)) rfl hn hU hnp
  have hN := L.alg.ne_zero _ _ hd
  have eSum := (L.alg.add t m (n * p) haD hnp).2
  have dk := L.pow.int_defined b k b0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hn | exact hdj | exact hd | apply And.intro
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hn | exact hdj | exact hd | exact haC | exact hD | exact hN | exact dk | apply And.intro
  · simpa only [L.pow.pow_int, mul_assoc, mul_zero, U, P] using dh.const_mul (P.pow e m)
  · rw [haE, eSum]
    simp only [L.pow.pow_int]
    linear_combination (P.pow e m * P.pow t m * P.pow (c + d * P.pow t n) q) * he

end

end OSR.Rubi
