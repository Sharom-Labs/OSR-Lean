module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To038WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Nested monomial reductions at integral orders

The printed factors simplify to constants by the integer power laws. The
integrands and residual integrals stay the same. In particular, these variants
also apply at nonzero points on the cuts of the preceding variants.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- For integral inner and outer orders, the two monomial factors have no branch cut away from zero. -/
def rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders : CalculusRule :=
  { rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting with
    id := "integration.rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:39"
    result := .app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "b") (.var "q"))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "m"), .int (.var "n"), .int (.var "p"), .int (.var "q")] }

def rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem two_nested_monomials_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders,
      rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting] at hc hF ⊢
    simp only [AllIntegrandsDefined] 
    slope_values [rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting] at hc hF ⊢
    have ht : t ≠ 0 := L.pow.ne_zero _ _ hF.1.2.1
    have ha : env "a" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hb : env "b" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    have hu := hF.1.1
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hc
    have hmnpq : env "m" * env "p" + env "n" * env "q" = ((m*p+n*q : ℤ) : ℂ) := by
      rw [hm, hn, hp, hq]; push_cast; rfl
    refine ⟨⟨hu, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hmnpq]; exact L.pow.int_defined t (m*p+n*q) ht
    · rw [hp]; exact L.pow.int_defined _ p ha
    · rw [hq]; exact L.pow.int_defined _ q hb
    · rw [hmnpq, hm, hn, hp, hq]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow,
        zpow_add₀ ht, ← zpow_mul]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders_holds_complex :
    rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => two_nested_monomials_hold E⟩

/-- Integral orders give a constant coefficient on every nonzero chart, including the negative axis. -/
def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor with
    id := "integration.rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:34"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.var "p")) (.pow (.var "c") (.var "q"))) (.pow (.var "d") (.var "r"))) (.pow (.pow (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "i"), .int (.var "j"), .int (.var "k"), .int (.var "m"), .int (.var "p"), .int (.var "q"), .int (.var "r")] }

def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem nested_monomials_34_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders, rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor,
      rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have ht : t ≠ 0 := L.pow.ne_zero _ _ hF.1.1.2.1
    have ha : env "a" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.1.1.2 (by simp [h])
    have hb : env "b" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.1.2.2 (by simp [h])
    have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hd : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    have hat : env "a" * t ≠ 0 := mul_ne_zero ha ht
    obtain ⟨⟨i, hiI⟩, ⟨j, hjI⟩, ⟨k, hkI⟩, ⟨m, hmI⟩, ⟨p, hpI⟩, ⟨q, hqI⟩, ⟨r, hrI⟩⟩ := hc
    have htotal : env "m" + env "i" * env "p" + env "j" * env "q" + env "k" * env "r" = ((m + i * p + j * q + k * r : ℤ) : ℂ) := by
      rw [hiI, hjI, hkI, hmI, hpI, hqI, hrI]; push_cast; ring
    have hden : env "i" * env "p" + env "j" * env "q" + env "k" * env "r" = ((i * p + j * q + k * r : ℤ) : ℂ) := by
      rw [hiI, hjI, hkI, hpI, hqI, hrI]; push_cast; ring
    refine ⟨⟨hF.1.1.1.1, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [htotal]; exact L.pow.int_defined _ (m + i * p + j * q + k * r) hat
    · rw [hpI]; exact L.pow.int_defined _ p hb
    · rw [hqI]; exact L.pow.int_defined _ q hc0
    · rw [hrI]; exact L.pow.int_defined _ r hd
    · rw [hden]; exact L.pow.int_defined _ (i * p + j * q + k * r) ha
    · rw [hden]
      simpa only [PowerExtension.complexWithHeads, Complex.cpow_intCast] using zpow_ne_zero (i * p + j * q + k * r) ha
    · rw [hden, htotal, hiI, hjI, hkI, hmI, hpI, hqI, hrI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow,
        zpow_add₀ ht, zpow_add₀ ha, zpow_neg_one, ← zpow_mul]
      field_simp [ha, ht, zpow_ne_zero _ ha, zpow_ne_zero _ ht]
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => nested_monomials_34_hold E⟩

/-- Integral orders give a constant coefficient on every nonzero chart, including the negative axis. -/
def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor with
    id := "integration.rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.var "p")) (.pow (.var "c") (.var "q"))) (.pow (.pow (.var "a") (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "i"), .int (.var "j"), .int (.var "m"), .int (.var "p"), .int (.var "q")] }

def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem nested_monomials_35_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders, rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor,
      rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have ht : t ≠ 0 := L.pow.ne_zero _ _ hF.1.2.1
    have ha : env "a" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.1.2 (by simp [h])
    have hb : env "b" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    have hat : env "a" * t ≠ 0 := mul_ne_zero ha ht
    obtain ⟨⟨i, hiI⟩, ⟨j, hjI⟩, ⟨m, hmI⟩, ⟨p, hpI⟩, ⟨q, hqI⟩⟩ := hc
    have htotal : env "m" + env "i" * env "p" + env "j" * env "q" = ((m + i * p + j * q : ℤ) : ℂ) := by
      rw [hiI, hjI, hmI, hpI, hqI]; push_cast; ring
    have hden : env "i" * env "p" + env "j" * env "q" = ((i * p + j * q : ℤ) : ℂ) := by
      rw [hiI, hjI, hpI, hqI]; push_cast; ring
    refine ⟨⟨hF.1.1.1, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [htotal]; exact L.pow.int_defined _ (m + i * p + j * q) hat
    · rw [hpI]; exact L.pow.int_defined _ p hb
    · rw [hqI]; exact L.pow.int_defined _ q hc0
    · rw [hden]; exact L.pow.int_defined _ (i * p + j * q) ha
    · rw [hden]
      simpa only [PowerExtension.complexWithHeads, Complex.cpow_intCast] using zpow_ne_zero (i * p + j * q) ha
    · rw [hden, htotal, hiI, hjI, hmI, hpI, hqI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow,
        zpow_add₀ ht, zpow_add₀ ha, zpow_neg_one, ← zpow_mul]
      field_simp [ha, ht, zpow_ne_zero _ ha, zpow_ne_zero _ ht]
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => nested_monomials_35_hold E⟩

/-- Integral orders give a constant coefficient on every nonzero chart, including the negative axis. -/
def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders : CalculusRule :=
  { rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor with
    id := "integration.rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "b") (.var "q"))) (.pow (.var "c") (.var "r"))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "m"), .int (.var "n"), .int (.var "k"), .int (.var "p"), .int (.var "q"), .int (.var "r")] }

def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.heads : List HeadSemantics := []

private theorem nested_monomials_38_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders, rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor,
      rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders] at hc hF ⊢
    have ht : t ≠ 0 := L.pow.ne_zero _ _ hF.1.2.1
    have ha : env "a" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.1.2.2 (by simp [h])
    have hb : env "b" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    obtain ⟨⟨m, hmI⟩, ⟨n, hnI⟩, ⟨k, hkI⟩, ⟨p, hpI⟩, ⟨q, hqI⟩, ⟨r, hrI⟩⟩ := hc
    have htotal : env "m" * env "p" + env "n" * env "q" + env "k" * env "r" = ((m * p + n * q + k * r : ℤ) : ℂ) := by
      rw [hmI, hnI, hkI, hpI, hqI, hrI]; push_cast; ring
    refine ⟨⟨hF.1.1.1, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [htotal]; exact L.pow.int_defined _ (m * p + n * q + k * r) ht
    · rw [hpI]; exact L.pow.int_defined _ p ha
    · rw [hqI]; exact L.pow.int_defined _ q hb
    · rw [hrI]; exact L.pow.int_defined _ r hc0
    · rw [htotal, hmI, hnI, hkI, hpI, hqI, hrI]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow,
        zpow_add₀ ht, ← zpow_mul]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders_holds_complex :
    rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactorAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => nested_monomials_38_hold E⟩

end OSR.Rubi
