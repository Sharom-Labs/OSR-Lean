module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules001To002WithArccotOrArctanOfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules016To017WithPowersOfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules019To021WithPowersOfQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_of_laws_in_section_05_03_07 [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.conditions rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.body rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.result rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting, AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨⟨⟨⟨H1, H2⟩, H3⟩, H4⟩, H5⟩ := hF
  rw [show (c * (a + b * P.pow x n)⁻¹)⁻¹ = a * c⁻¹ + b * P.pow x n * c⁻¹ by
      rw [mul_inv, inv_inv]; ring] at *
  have H6 : c ≠ 0 := left_ne_zero_of_mul H3
  exact ⟨⟨⟨⟨H6, H1, H6⟩, H4⟩, H5⟩, rfl⟩

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_off_all_cuts : rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.HoldsOffAllCuts .complex := rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_of_laws_in_section_05_03_07 InterpretationLaws.complex

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_complex : rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_off_all_cuts

end OSR.Rubi
