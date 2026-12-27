module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_02.StatedRules001To003
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.2 #3: rewriting as the same integral. -/
theorem rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.conditions
      rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.body rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.result
      rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated_holds_real : rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .real :=
  rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated_holds_complex : rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_02Rule003LinearPowerTimesExpPowerTimesPowerOfBinomialInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.conditions rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.body rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.result rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e,
      env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + -1) (r := P.pow (c + d * x) m * (c + d
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := m + -1 * 1) (r := P.pow (c + d * x) m * (c + d
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := P.pow F (g * (e + f * x))) (e := n + -1) (r := P.pow (P.pow F (g
      * (e + f * x))) n * (P.pow F (g * (e + f * x)))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2]
  have hp4 := L.shift (v := a + b * P.pow (P.pow F (g * (e + f
      * x))) n) (e := p + 1) (r := P.pow (a + b * P.pow (P.pow F (g * (e + f * x))) n) p * (a + b
      * P.pow (P.pow F (g * (e + f * x))) n)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow (P.pow F (g * (e + f
      * x))) n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow (P.pow F (g * (e + f
      * x))) n) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2]
  have hn1 : f * g ≠ 0 := by
    rw [show f * g = f * g by ring]
    exact mul_ne_zero (H5) (H4)
  obtain ⟨hb1, hb1p⟩ := K.defined F (e * g) (f * g) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2.1) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H9))
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : b * f * g * n * (p + 1) * I.ln F ≠ 0 := by
    rw [show b * f * g * n * (p + 1) * I.ln F = b * f * g * I.ln F * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H7) (H5)) (H4)) (hn2))
        (H6)) (hn3)
  refine ⟨⟨hp2.1, ⟨H11, H12⟩, hp4.1⟩, ⟨⟨⟨⟨H10, ⟨H11, H12⟩, hp4.1⟩, hb1, hn4⟩, hb1, hn4⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (g * (e + f * x)) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (c + d * x) m = X1 at *
  generalize P.pow F (g * (e + f * x)) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize I.ln F = X5 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction_holds_real : rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.HoldsForAllExponents .real := rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction_holds_complex : rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <| rubi02_02Rule002LinearPowerTimesExpPowerTimesPowerOfBinomialInExpReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

end

end OSR.Rubi
