module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRule019XPowerTimesLinearInArctanOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules005To009WithPowersOfXBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules010To015OfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules020To024OfXPower -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.conditions rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.body rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have h0 := L.pow.ne_zero _ _ H5
  have e : (P.pow x (-(k2 : 𝕜)) * c⁻¹)⁻¹ = c * P.pow x k2 := by
    rw [show -(k2 : 𝕜) = ((-k2 : ℤ) : 𝕜) by
        push_cast; rfl, L.pow.pow_int, L.pow.pow_int, zpow_neg, mul_inv, inv_inv, inv_inv, mul_comm]
  first | rw [e] | rw [neg_one_mul, e] | simp only [e]
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  simp only [hp1.2, and_true] at H6 H7 ⊢
  have hn1 : a + I.arctan (c * x ^ k2) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x ^ k2)) (e := (k1 : 𝕜)) (r := (a + I.arctan
      (c * x ^ k2) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.arctan (c * x ^ k2) = (a + I.arctan (c * x ^ k2) * b) by ring, ])
  have h9 : P.powDefined x (-(k2 : 𝕜)) := by simpa using L.pow.int_defined x (-k2) h0
  exact ⟨H4, ⟨⟨⟨h9, H3⟩, mul_ne_zero (L.alg.ne_zero _ _ h9) (inv_ne_zero H3)⟩, H6⟩, H7⟩

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
