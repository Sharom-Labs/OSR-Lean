module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules028To042OfExp -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_07Rule017ExpTimesSecPowerReduction` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate : CalculusRule := {rubi04_07_07Rule017ExpTimesSecPowerReduction with
  id := rubi04_07_07Rule017ExpTimesSecPowerReduction.id ++ "Nondegenerate"
  conditions := rubi04_07_07Rule017ExpTimesSecPowerReduction.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.conditions rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.body
        rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.result rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate, rubi04_07_07Rule017ExpTimesSecPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 2) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 2 + -1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sec (d + e * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.fn .sec
      (d + e * x)) n * (I.fn .sec (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : e ^ 2 * (n + -1 * 1) * (n + -1 * 2) ≠ 0 := by
    rw [show e ^ 2 * (n + -1 * 1) * (n + -1 * 2) = (n - 2) * (n - 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H3)) (hn2)) (pow_ne_zero _ H6)
  have hn4 : e * (n + -1 * 1) ≠ 0 := by
    rw [show e * (n + -1 * 1) = (n - 1) * e by ring]
    exact mul_ne_zero (hn2) (H6)
  refine ⟨⟨H7, H8, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, H8, hp1.1⟩, hn3⟩, ⟨H7, H8, hp2.1⟩, hn4⟩, H1, hn3⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩, fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1,
      hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h
      (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n *
      (b * c * I.ln F - e * n * I.fn .sec (d + e * x) * I.sin (d + e * x) + e * I.fn .sec
      (d + e * x) * I.sin (d + e * x)))) / ((n - 1) * e * I.fn .sec (d + e * x) ^ 2)) (L.fn.tan_eq_sin_mul_sec
      (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n) /
      ((n - 1) * I.fn .sec (d + e * x))) (L.fn.cos_eq_inv_sec (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow F (c * (a + b * x)) * P.pow (I.fn .sec (d + e * x)) n)
      (L.fn.sin_sq_eq_one_sub_inv_sec_sq (d + e * x)) ?_
  have hx1 : I.fn .sec (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : n + -1 * 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  rw [show n - 1 = n + -1 * 1 by ring]
  generalize I.ln F = X1 at *
  generalize I.fn .sec (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.tan (d + e * x) = X5 at *
  generalize I.sin (d + e * x) = X6 at *
  generalize I.cos (d + e * x) = X7 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  generalize eD2 : n + -1 * 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate_holds_real : rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate_holds_complex : rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi04_07_07Rule017ExpTimesSecPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

/-- `rubi04_07_07Rule018ExpTimesCscPowerReduction` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate : CalculusRule := {rubi04_07_07Rule018ExpTimesCscPowerReduction with
  id := rubi04_07_07Rule018ExpTimesCscPowerReduction.id ++ "Nondegenerate"
  conditions := rubi04_07_07Rule018ExpTimesCscPowerReduction.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.conditions rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.body
        rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.result rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate, rubi04_07_07Rule018ExpTimesCscPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 2 + -1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .csc (d + e * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.fn .csc
      (d + e * x)) n * (I.fn .csc (d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : e ^ 2 * (n + -1 * 1) * (n + -1 * 2) ≠ 0 := by
    rw [show e ^ 2 * (n + -1 * 1) * (n + -1 * 2) = (n - 2) * (n - 1) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H3)) (hn2)) (pow_ne_zero _ H6)
  have hn4 : e * (n + -1 * 1) ≠ 0 := by
    rw [show e * (n + -1 * 1) = (n - 1) * e by ring]
    exact mul_ne_zero (hn2) (H6)
  refine ⟨⟨H7, H8, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, H8, hp1.1⟩, hn3⟩, ⟨H7, H8, hp2.1⟩, hn4⟩, H1, hn3⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1,
      hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h
      (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n *
      (b * c * I.ln F + I.cos (d + e * x) * I.fn .csc (d + e * x) * e * n - I.cos
      (d + e * x) * I.fn .csc (d + e * x) * e)) / ((n - 1) * e * I.fn .csc (d + e * x) ^ 2))
      (L.fn.cot_csc (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n) /
      ((n - 1) * I.fn .csc (d + e * x))) (L.fn.sin_csc (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow F (c * (a + b * x)) * P.pow (I.fn .csc (d + e * x)) n)
      (L.fn.cos_sq_eq_one_sub_inv_csc_sq (d + e * x)) ?_
  have hx1 : I.fn .csc (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : n + -1 * 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  rw [show n - 1 = n + -1 * 1 by ring]
  generalize I.ln F = X1 at *
  generalize I.fn .csc (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .cot (d + e * x) = X5 at *
  generalize I.cos (d + e * x) = X6 at *
  generalize I.sin (d + e * x) = X7 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  generalize eD2 : n + -1 * 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate_holds_real : rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate_holds_complex : rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi04_07_07Rule018ExpTimesCscPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.result rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (-1 + 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq - 2 * f * L.fn.sq
        (d * 2⁻¹ + e * x * 2⁻¹)
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.cos (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_real : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .real := rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_off_all_cuts : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.HoldsOffAllCuts .complex := rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.result rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.sin (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_real : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .real := rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_off_all_cuts : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.HoldsOffAllCuts .complex := rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
