module

public import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Splitting an integer quadratic power into linear factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower : CalculusRule := { rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients with
  id := "integration.rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:107"
  conditions := [.int (.var "p"), .ne (.var "c") (.int 0),
    .eq (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))] }

noncomputable def rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.conditions rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.body rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.result rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H6, Hr, _⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hQ := L.pow.ne_zero _ _ H9
  generalize hs : I.root (-1 * a * c) 2 = r at Hr ⊢
  have hr : r ^ 2 = -(a * c) := by
    rw [← hs, L.root_sq _ Hr]
    ring
  have factor : c * (a + c * x ^ 2) = (-1 * r + c * x) * (r + c * x) := by
    linear_combination hr
  have h₀ := mul_ne_zero H6 hQ
  rw [factor] at h₀
  obtain ⟨hMinus, hPlus⟩ := mul_ne_zero_iff.mp h₀
  have hpC := L.pow.int_defined _ k1 H6
  have hpMinus := L.pow.int_defined _ k1 hMinus
  have hpPlus := L.pow.int_defined _ k1 hPlus
  refine ⟨⟨⟨⟨H7, H8⟩, Hr, hpMinus⟩, Hr, hpPlus⟩,
    ⟨hpC, by rw [L.pow.pow_int]; exact zpow_ne_zero k1 H6⟩, ?_⟩
  simp only [L.pow.pow_int]
  have hp := congrArg (fun u : 𝕜 => u ^ k1) factor
  simp only [mul_zpow] at hp
  generalize P.pow (d + e * x) m = U, P.pow (f + g * x) n = V
  rw [mul_comm (c ^ k1), ← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero k1 H6)] at hp
  rw [hp]
  ring

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads],
    fun E _ => rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower.heads],
    fun E _ => rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
