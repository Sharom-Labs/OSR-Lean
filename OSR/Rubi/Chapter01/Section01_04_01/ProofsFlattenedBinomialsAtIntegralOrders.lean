module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To077WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Flattening binomial powers at integral orders

The integer power laws give the constant multipliers of the printed residual
integrals without needing any cut of their bases.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral orders the printed factor is a constant, including on the old cut. -/
def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor with
    id := "integration.rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:4"
    result := .app2 .mul (.app2 .mul (.pow (.var "c") (.var "p")) (.pow (.var "a") (.app2 .mul (.var "p") (.var "q")))) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "p") :: .int (.var "q") :: rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor.conditions }

def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem flattened_binomials_51_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders, rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor,
      rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have hz : (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow t (env "n")) ≠ 0 := L.pow.ne_zero _ _ hF.2.1.2
    have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    have ha : env "a" ≠ 0 := hc.2.2.2.1
    have hU : 1 + env "b" * (PowerExtension.complexWithHeads E).pow t (env "n") * (env "a")⁻¹ =
        (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow t (env "n")) * (env "a")⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ ha]
    obtain ⟨⟨p, hpI⟩, ⟨q, hqI⟩, _⟩ := hc
    have hpq : env "p" * env "q" = ((p * q : ℤ) : ℂ) := by
      rw [hpI, hqI]; push_cast; rfl
    refine ⟨⟨hF.1, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hpq, hU]; exact ⟨⟨hF.2.1.1, ha⟩, L.pow.int_defined _ (p * q) (mul_ne_zero hz (inv_ne_zero ha))⟩
    · rw [hpI]; exact L.pow.int_defined _ p hc0
    · rw [hpq]; exact L.pow.int_defined _ (p * q) ha
    · rw [hU, hpq, hpI, hqI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow, inv_zpow,
        ← zpow_mul]
      field_simp [zpow_ne_zero _ ha]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => flattened_binomials_51_hold E⟩

/-- At integral orders the printed factor is a constant, including on the old cut. -/
def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor with
    id := "integration.rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:13"
    result := .app2 .mul (.pow (.var "e") (.var "p")) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "p") :: .int (.var "q") :: .int (.var "r") :: rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor.conditions }

def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem flattened_binomials_67_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders, rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor,
      rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have ha : (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow t (env "n")) ≠ 0 := L.pow.ne_zero _ _ hF.2.1.1.2
    have hc0 : (env "c" + env "d" * (PowerExtension.complexWithHeads E).pow t (env "n")) ≠ 0 := L.pow.ne_zero _ _ hF.2.1.2.2
    have he : env "e" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    obtain ⟨⟨p, hpI⟩, ⟨q, hqI⟩, ⟨r, hrI⟩, _⟩ := hc
    have hpq : env "p" * env "q" = ((p * q : ℤ) : ℂ) := by
      rw [hpI, hqI]; push_cast; rfl
    have hpr : env "p" * env "r" = ((p * r : ℤ) : ℂ) := by
      rw [hpI, hrI]; push_cast; rfl
    refine ⟨⟨⟨hF.1, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [hpq]; exact ⟨hF.2.1.1.1, L.pow.int_defined _ (p * q) ha⟩
    · rw [hpr]; exact ⟨hF.2.1.2.1, L.pow.int_defined _ (p * r) hc0⟩
    · rw [hpI]; exact L.pow.int_defined _ p he
    · rw [hpq, hpr, hpI, hqI, hrI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow, ← zpow_mul]
      rw [mul_comm p q, mul_comm p r]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => flattened_binomials_67_hold E⟩

/-- At integral orders the printed factor is a constant, including on the old cut. -/
def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor with
    id := "integration.rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:23"
    result := .app2 .mul (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "q"))) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "p") :: .int (.var "q") :: .int (.var "r") :: .int (.var "s") :: rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor.conditions }

def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem flattened_binomials_77_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders, rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor,
      rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have ha : (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow t (env "n")) ≠ 0 := L.pow.ne_zero _ _ hF.1.2.1.2
    have hc0 : (env "c" + env "d" * (PowerExtension.complexWithHeads E).pow t (env "n")) ≠ 0 := L.pow.ne_zero _ _ hF.2.1.2
    have he : env "e" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hf : env "f" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    obtain ⟨⟨p, hpI⟩, ⟨q, hqI⟩, ⟨r, hrI⟩, ⟨s, hsI⟩, _⟩ := hc
    have hpr : env "p" * env "r" = ((r * p : ℤ) : ℂ) := by
      rw [hpI, hrI]; push_cast; ring
    have hqs : env "q" * env "s" = ((s * q : ℤ) : ℂ) := by
      rw [hqI, hsI]; push_cast; ring
    refine ⟨⟨⟨hF.1.1, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hpr]; exact ⟨hF.1.2.1.1, L.pow.int_defined _ (r * p) ha⟩
    · rw [hqs]; exact ⟨hF.2.1.1, L.pow.int_defined _ (s * q) hc0⟩
    · rw [hpI]; exact L.pow.int_defined _ p he
    · rw [hqI]; exact L.pow.int_defined _ q hf
    · rw [hpr, hqs, hpI, hqI, hrI, hsI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow, ← zpow_mul]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => flattened_binomials_77_hold E⟩

end OSR.Rubi
