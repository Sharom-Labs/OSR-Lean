module

public import Mathlib.Data.Real.Basic
public import OSR.Toolkit.RubiProvenance
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsHalfPowerExpansionsOffCut
public import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRule025OffRootCut
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Rules of section 1.2.3.3 with principal values, from the laws near a point

The proofs from the laws near a point hold for the turned branch too (`InterpretationLawsNearPoint.turned`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_holds_with_principal_values :
    rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.HoldsWithPrincipalValuesWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_turned (by decide) rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_holds_complex.1
    (fun _ E => branchCutsAreThin_of_moves (by decide)) (.inl rfl) fun E _ δ h0 h1 =>
      rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.turned E h0 h1) (root_defined_of_pow_defined_of_not_int_turned E δ)

/-- The proof of `rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut_holds_complex`, from the laws. -/
theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.conditions
      rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.body rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.result
      rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut, rubi01_02_03_03Rule025BinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨⟨⟨⟨he, hc⟩, hd⟩, hr⟩, rfl, _, ha, ⟨k, hk⟩, _⟩ := hc
  have p (j : ℤ) (q : 𝕜) (hq : q = n * 2⁻¹ * j) : P.pow x q = (x ^ k) ^ j := by
    rw [hq, hk, ← Int.cast_mul, L.pow.pow_int, zpow_mul]
  have p1 := p 2 n (by push_cast; ring)
  have p2 := p 4 (2 * n) (by push_cast; ring)
  have py := p 1 (n * 2⁻¹) (by simp)
  have hD : P.powDefined x (n * 2⁻¹) := by
    rw [hk]
    exact L.pow.int_defined x k (L.pow.ne_zero x n hF.1)
  have r2 := L.root_sq _ hd
  obtain ⟨hx, -, hN⟩ := hF
  rw [p1, p2] at hN
  rw [p1, p2, py]
  simp only [zpow_one]
  generalize I.root (-2 * d * e⁻¹ + -1 * b * c⁻¹) 2 = r at *
  generalize x ^ k = y at *
  have eq : a + b * y ^ (2 : ℤ) + c * y ^ (4 : ℤ) =
      c * ((d * e⁻¹ + r * y + -1 * y ^ (2 : ℤ)) * (d * e⁻¹ + -1 * r * y + -1 * y ^ (2 : ℤ))) := by
    have ea : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linear_combination -ha
    have eb : b = -c * r ^ 2 - 2 * c * (d * e⁻¹) := by
      rw [r2]
      field_simp
      ring
    rw [ea, eb]
    simp only [zpow_ofNat]
    ring
  rw [eq] at hN
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have cr : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hr
  refine ⟨by tauto, by tauto, ?_⟩
  rw [eq]
  have ed : d = e * (d * e⁻¹) := by field_simp
  have : d + e * y ^ (2 : ℤ) = e * (d * e⁻¹ + y ^ (2 : ℤ)) := by rw [mul_add, ← ed]
  rw [this]
  simp only [zpow_ofNat] at *
  generalize d * e⁻¹ = D at *
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hu hw ⊢
  field_simp
  ring


theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut_holds_with_principal_values :
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned_of_integers [(.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))] (by decide)
    (fun env hc hi e he => by
      obtain rfl := List.mem_singleton.1 he
      exact exists_integer_of_int (hc _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    fun δ h0 h1 => rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut_holds_of_laws (InterpretationLawsNearPoint.turned _ h0 h1)

end OSR.Rubi
