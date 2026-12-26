module

public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules001To005OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting
import OSR.Toolkit.ConstantFactor

@[expose] public section
noncomputable section

/-! # Normalizing a binomial by a nonzero constant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

local notation "originalRule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewriting

/-- For integral `p` or a positive real intercept, the normalizing factor is just `a^p`.
Neither the slope nor the inner exponent must be nonzero. -/
def rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale : CalculusRule := { originalRule with
  id := "integration.rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:81"
  result := .app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")
  conditions := [.ne (.var "a") (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0))]
  offCutComplex := [] }

local notation "rule" => rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem normalized_power (L : InterpretationLaws I P)
    (positive : ∀ a z p, I.lt 0 a → P.powDefined (a * z) p →
      P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p)
    {a z p : 𝕜} (ha : a ≠ 0) (h : (∃ k : ℤ, p = k) ∨ I.lt 0 a)
    (hp : P.powDefined (a * z) p) :
    P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p := by
  rcases h with ⟨k, rfl⟩ | h
  · exact ⟨L.pow.int_defined _ _ ha, L.pow.int_defined _ _ (right_ne_zero_of_mul (L.pow.ne_zero _ _ hp)),
      by simp only [L.pow.pow_int, mul_zpow]⟩
  · exact positive _ _ _ h hp

local notation "U₀" => Expr.app2 OSR.BinaryOperation.add (Expr.var "a")
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n")))
local notation "V₀" => Expr.app2 OSR.BinaryOperation.add (Expr.int 1) (Expr.app2 OSR.BinaryOperation.mul
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n")))
  (Expr.pow (Expr.var "a") (Expr.int (-1))))

/-- Keep the other factor on its original side of the binomial. -/
def normalizedBinomialProduct (left : Bool) (base weight : Expr) : Expr :=
  if left then .app2 .mul (.pow base (.var "p")) weight else .app2 .mul weight (.pow base (.var "p"))

/-- The same normalization works with any unchanged weight and in either factor order. -/
theorem normalizedBinomialConstantScale_holds (L : InterpretationLaws I P)
    (positive : ∀ a z p, I.lt 0 a → P.powDefined (a * z) p →
      P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p)
    (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" (rule).conditions (normalizedBinomialProduct left U₀ W)
      (rule).result [("I1", normalizedBinomialProduct left V₀ W)] := by
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hx => ?_) (fun env _ x y _ _ => ?_)
  · let ρ := Function.update env "x" x
    have hw : TermIsDefined I P ρ W := by
      cases left with
      | false => exact hx.1
      | true => exact hx.2
    have hU : TermIsDefined I P ρ (Expr.pow U₀ (Expr.var "p")) := by
      cases left with
      | false => exact hx.2
      | true => exact hx.1
    simp only [rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale,
      AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      ite_true, ite_false, Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hU
    obtain ⟨ha, hh⟩ := hc
    have eq : env "a" * (1 + env "b" * P.pow x (env "n") * (env "a")⁻¹) =
        env "a" + env "b" * P.pow x (env "n") := by field_simp
    obtain ⟨hA, hN, hprod⟩ := normalized_power L positive ha hh
      (z := 1 + env "b" * P.pow x (env "n") * (env "a")⁻¹) (eq.symm ▸ hU.2)
    rw [eq] at hprod
    have hV : TermIsDefined I P ρ (Expr.pow V₀ (Expr.var "p")) := by
      simp only [ρ, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, true_and, and_true, ite_true, ite_false,
        Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_neg, zpow_neg_one]
      exact ⟨⟨hU.1, fun _ => ha⟩, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [AllIntegrandsDefined, List.mem_singleton, forall_eq]
      cases left with
      | false => exact ⟨⟨hw, hV⟩, trivial⟩
      | true => exact ⟨⟨hV, hw⟩, trivial⟩
    · exact ⟨trivial, trivial, Or.inr hA⟩
    · cases left <;>
        simp only [normalizedBinomialProduct, Bool.false_eq_true, ite_false, ite_true,
          rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale, exprValue, Expr.closed,
          Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true,
          ite_true, ite_false, Int.cast_one, Int.cast_neg, zpow_neg_one, hprod] <;> ring
  · simp [rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale, exprValue, Expr.closed]

/-- Positive real scaling preserves definedness, also over the complex slit plane. -/
theorem normalizedBinomialConstantScale_holds_real (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents .real .real "x" (rule).conditions (normalizedBinomialProduct left U₀ W)
      (rule).result [("I1", normalizedBinomialProduct left V₀ W)] :=
  normalizedBinomialConstantScale_holds InterpretationLaws.real (fun a z p ha hp =>
    have h := Section01_01_02_09.real_pow_pos_mul a z p ha hp
    ⟨Section01_01_02_09.real_powDefined_of_pos a p ha, h.1, h.2.1⟩) left W

theorem normalizedBinomialConstantScale_holds_complex (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents .complex .complex "x" (rule).conditions (normalizedBinomialProduct left U₀ W)
      (rule).result [("I1", normalizedBinomialProduct left V₀ W)] :=
  normalizedBinomialConstantScale_holds InterpretationLaws.complex (fun a z p ha hp =>
    have h := Section01_01_02_09.complex_pow_pos_mul a z p ha hp
    ⟨Section01_01_02_09.complex_powDefined_of_pos a p ha, h.1, h.2.1⟩) left W

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale_holds_real : (rule).HoldsForAllExponents .real :=
  normalizedBinomialConstantScale_holds_real false (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))

theorem rubi01_01_03_02Rule105XPowerTimesBinomialPowerRewritingConstantScale_holds_complex : (rule).HoldsForAllExponents .complex :=
  normalizedBinomialConstantScale_holds_complex false (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))

end OSR.Rubi
