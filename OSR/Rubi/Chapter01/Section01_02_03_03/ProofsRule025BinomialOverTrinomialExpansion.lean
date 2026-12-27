module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.3.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_02_03_03Rule025BinomialOverTrinomialExpansion` with a change: the condition -2 d/e - b/c > 0; of the tests, n2 = 2 n, c d² = a e², n/2
an integer, c ≠ 0, and e ≠ 0 are kept. Without it: over ℝ the result contains √(-2 d/e - b/c), which
has no value if the radicand is negative. -/
def rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate : CalculusRule := {rubi01_02_03_03Rule025BinomialOverTrinomialExpansion with
  id := rubi01_02_03_03Rule025BinomialOverTrinomialExpansion.id ++ "Nondegenerate"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .gt (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)]}

theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  refine InterpretationLaws.real.reduction_holds (derivative% rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule025BinomialOverTrinomialExpansionNondegenerate, rubi01_02_03_03Rule025BinomialOverTrinomialExpansion,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_lt, real_root_two,
    real_root_defined_two] at hc hF ⊢
  obtain ⟨rfl, h1, ⟨k, hk⟩, ⟨-, h2⟩, he, hc⟩ := hc
  obtain ⟨hx, -, hN⟩ := hF
  have hh : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n * 2⁻¹ = k := hx.imp_right fun h => ⟨h.1, k, hk⟩
  have hpow : ∀ (j : ℤ) (q : ℝ), q = n * 2⁻¹ * j → x ^ q = (x ^ (n * 2⁻¹)) ^ j := by
    rintro j q rfl
    rcases hx with hx | hx
    · rw [Real.rpow_mul hx.le, Real.rpow_intCast]
    · rw [hk, ← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  have p1 := hpow 2 n (by push_cast; ring)
  have p2 := hpow 4 (2 * n) (by push_cast; ring)
  have hr : 0 < -2 * d * e⁻¹ + -1 * b * c⁻¹ := by linarith
  have hr0 := hr.ne'
  have r1 := (Real.sqrt_pos.2 hr).ne'
  have r2 := Real.sq_sqrt hr.le
  have r3 := hr.le
  generalize √(-2 * d * e⁻¹ + -1 * b * c⁻¹) = r at *
  rw [p1, p2] at hN
  rw [p1, p2]
  generalize x ^ (n * 2⁻¹) = y at *
  have eq : a + b * y ^ (2 : ℤ) + c * y ^ (4 : ℤ) =
      c * ((d * e⁻¹ + r * y + -1 * y ^ (2 : ℤ)) * (d * e⁻¹ + -1 * r * y + -1 * y ^ (2 : ℤ))) := by
    have ea : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linear_combination -h1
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
  have cr : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) r1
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

end OSR.Rubi
