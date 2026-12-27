module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.5.7: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

def rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests : CalculusRule :=
  { rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitution with
    id := "integration.rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
      .ne (.var "f") (.int 0)] }

theorem rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests.conditions rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests.body rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests.result
      rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests.integrals rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp (config := {decide := true}) only [rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests, rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitution, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF ⊢
  generalize env "I1" = I1, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (m + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (e + f * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (e + f * x)) ((2 * ↑j0 + 1)) = (I.tan (e + f * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (b * I.fn .sec (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (p + -1) h2 h2 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have p0 : ¬f = 0 := by first | assumption | grind
  have p1 : b ≠ 0 := left_ne_zero_of_mul n2
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 p1 x0 x1; grind) | grind)
  have N0 : I.tan (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.sin (e + f * x)) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (e + f * x)) ^ (-1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.tan (e + f * x)) ^ ((2 * j0 + 1) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.sin (e + f * x)) ^ (1 : ℤ)) * (((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : -1 + I.fn .sec (e + f * x) ^ 2 = (I.sin (e + f * x)) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 p1 x0 x1; grind) | grind)
  have N1 : -1 + I.fn .sec (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y1_0 : ((I.sin (e + f * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_1 : ((I.cos (e + f * x)) ^ (-2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (-1 + I.fn .sec (e + f * x) ^ 2) ^ (j0 : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_1])
  have i1 : P.powDefined (-1 + I.fn .sec (e + f * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (-1 + I.fn .sec (e + f * x) ^ 2) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (-1 + I.fn .sec (e + f * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (-1 + I.fn .sec (e + f * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : b ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0, k1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X1 at *
     generalize P.pow (b * I.fn .sec (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : b * I.fn .sec (e + f * x) ^ 2 = B1 at *
     generalize hB0 : I.tan (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1; grind)
       | grind
       | (clear * - q0 c0 s0 p0 p1 cc0 cs0 hB0 hB1 n1 n2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))


theorem rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests .real := rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real


theorem rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule005TanPowerTimesPowerOfSecSquaredSubstitutionWithoutSelectionTests_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


end OSR.Rubi
