module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionExponent

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi06_07_07Rule007ExpTimesSinhPowerReduction` with the condition `e ≠ 0`, which is necessary: for `e = 0` the result divides by 0.
For `b c = 0` the exponential is a constant; then `F` is positive (over `ℝ` it always is). -/
def rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate : CalculusRule := {rubi06_07_07Rule007ExpTimesSinhPowerReduction with
  id := rubi06_07_07Rule007ExpTimesSinhPowerReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule007ExpTimesSinhPowerReduction.conditions ++ [.ne (.var "e") (.int 0),
    .or (.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)) (.gt (.var "F") (.int 0))]}

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.conditions rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.body
        rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.result rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate, rubi06_07_07Rule007ExpTimesSinhPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H6, Hd⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 2) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 1) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 2 + -1) (r := P.pow (I.fn .sinh
      (d + e * x)) n * I.fn .sinh (d + e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.fn .sinh (d + e * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sinh
      (d + e * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hb1p : ∀ p, P.powDefined F p := by
    rcases Hd with hn1 | hn1
    · exact (K.defined F (a * c) (b * c) 0 x
          (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)).2
    · exact fun p => L.root_pow F p (L.root_of_pos F hn1).1 (L.root_of_pos F hn1).2
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  have hn4 : e ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show e ^ 2 * (n + 1) * (n + 2) = (n + 1) * (n + 2) * e ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (pow_ne_zero _ H6)
  have hn5 : e * (n + 1) ≠ 0 := by
    rw [show e * (n + 1) = e * (n + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨H7, L.sinh_defined _, hp1.1⟩, ⟨⟨⟨⟨⟨⟨H1, H7⟩, L.sinh_defined _, hp1.1⟩, hn4⟩, ⟨⟨H7,
      L.cosh_defined _⟩, L.sinh_defined _, hp2.1⟩, hn5⟩, H1, hn4⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, H1, hb1p⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, H1, hb1p⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow F (c * (a + b * x)) * P.pow (I.fn .sinh (d + e * x)) n) (L.fn.hsq
      (d + e * x)) ?_
  have hn6 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn7 : n + 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .sinh (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .cosh (d + e * x) = X5 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate_holds_real : rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi06_07_07Rule007ExpTimesSinhPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

end OSR.Rubi
