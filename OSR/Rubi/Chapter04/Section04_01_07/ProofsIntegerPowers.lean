module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.7: integrands rewritten with integer powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.conditions rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.body rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.result rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, k, rfl⟩ := hc
  obtain ⟨⟨H0, H1⟩, H2, H3⟩ := hF
  have s0 := L.pow.ne_zero _ _ H2
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H1)
  have w0 := L.pow.ne_zero _ _ H3
  have hq : I.fn .csc (e + f * x) = (I.sin (e + f * x))⁻¹ := L.fn.csc_eq _
  rw [hq] at H1 ⊢
  obtain ⟨d1, e1⟩ := L.pow_shift_int H1 (-(j * k)) (q := m + -1 * ↑j * ↑k) (by push_cast; ring)
  rw [L.pow.pow_int] at w0
  have fr : a + b * I.sin (e + f * x) ^ j = (b + a * (I.sin (e + f * x))⁻¹ ^ j) * I.sin (e + f * x) ^ j := by
    have := zpow_ne_zero j s0
    rw [inv_zpow]
    field_simp
    ring
  have z0 := left_ne_zero_of_mul (fr ▸ w0)
  have hd : P.powDefined d (↑j * ↑k) := by
    have := L.pow.int_defined d (j * k) d0
    simpa using this
  have pd : P.pow d (↑j * ↑k) = d ^ (j * k) := by rw [← L.pow.pow_int]; push_cast; rfl
  simp only [e1, pd, L.pow.pow_int]
  refine ⟨⟨⟨H0, d1⟩, ⟨H0, L.pow.int_defined _ _ (inv_ne_zero s0)⟩, L.pow.int_defined _ _ z0⟩, hd, ?_⟩
  rw [fr]
  clear fr
  generalize b + a * (I.sin (e + f * x))⁻¹ ^ j = U at *
  simp only [mul_zpow, inv_zpow, zpow_neg, inv_inv, mul_inv]
  rw [zpow_mul (I.sin (e + f * x))]
  have h1 := zpow_ne_zero (j * k) d0
  have h2 := zpow_ne_zero k (zpow_ne_zero j s0)
  field_simp

theorem rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_real : rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_complex : rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule073CscPowerTimesPowerOfBinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
