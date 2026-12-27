module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules026To057
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Integral powers of a quotient of binomials -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral `p` allows the quotient to split wherever its original power is defined. -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder : CalculusRule :=
  { rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
    id := "integration.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder"
    offCutComplex := []
    conditions := [.int (.var "p")] }

noncomputable def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder.heads : List HeadSemantics := []

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder.heads rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨⟨hn, hD⟩, hp⟩ := hF
  have eN : a * e + b * e * (PowerExtension.complexWithHeads E).pow x n =
      e * (a + b * (PowerExtension.complexWithHeads E).pow x n) := by ring
  rw [eN]
  obtain ⟨j, rfl⟩ := hc
  have hN := left_ne_zero_of_mul (L.pow.ne_zero _ _ hp)
  refine ⟨⟨⟨hn, L.pow.int_defined _ j hN⟩, ⟨hn, L.pow.int_defined _ j hD⟩, ?_⟩, ?_⟩
  · rw [L.pow.pow_int]
    exact zpow_ne_zero j hD
  · simp only [L.pow.pow_int, mul_zpow, inv_zpow]
    ring

def integralBinomialQuotientSample (s : String) : ℂ := if s = "a" then 0 else 1

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder_instance :
    IntegralCutPointInstance rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts.offCutComplex.head! integralBinomialQuotientSample (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals try simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCuts]
  all_goals integral_cut_point_values [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingIntegralOrder, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting]
  all_goals norm_num [integralBinomialQuotientSample, intValue?_eq_some_iff, Complex.ofReal_div,
    Complex.inv_re, Complex.inv_im, Complex.normSq]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
