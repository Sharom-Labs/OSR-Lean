module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To004WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- When both orders and the common monomial order are integral, no complex cut is needed. -/
def rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders : CalculusRule :=
  { rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting with
    id := "integration.rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:19"
    result := .app2 .mul (.app2 .mul (.pow (.var "b") (.var "p")) (.pow (.var "d") (.var "q"))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "n"), .int (.var "p"), .int (.var "q")] }

def rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem paired_monomials_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders,
      rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewriting] at hc hF ⊢
    have ht : t ≠ 0 := L.pow.ne_zero _ _ hF.1.2.1
    have hb : env "b" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have hd : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2.2 (by simp [h])
    obtain ⟨⟨n, hn⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hc
    have htotal : env "n" * (env "p" + env "q") = ((n*p+n*q : ℤ) : ℂ) := by
      rw [hn, hp, hq]; push_cast; ring
    refine ⟨⟨hF.1.1, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [htotal]; exact L.pow.int_defined _ (n*p+n*q) ht
    · rw [hp]; exact L.pow.int_defined _ p hb
    · rw [hq]; exact L.pow.int_defined _ q hd
    · rw [htotal, hn, hp, hq]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow,
        zpow_add₀ ht, ← zpow_mul]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders_holds_complex :
    rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_01_02_03Rule001FunctionTimesTwoXPowersRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => paired_monomials_hold E⟩

/-- At integral `p` the proportionality factor is constant, even when the second binomial lies on its cut. -/
def rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder : CalculusRule :=
  { rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor with
    id := "integration.rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:22"
    result := .app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "p")) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "p") :: rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor.conditions }

def rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder.heads : List HeadSemantics := []

private theorem proportional_binomial_order_holds (E : HeadInterpretation ℂ) :
    let r := rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder,
      rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor,
      rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting] at hc hF ⊢
    obtain ⟨⟨p, hp⟩, hab, _, ⟨hd, hratio⟩, _⟩ := hc
    set X := (PowerExtension.complexWithHeads E).pow t (env "n")
    have hproportional : env "a" + env "b" * X =
        (env "b" * (env "d")⁻¹) * (env "c" + env "d" * X) := by
      field_simp
      linear_combination -hab
    have hq := hF.2.2
    have hnew : (PowerExtension.complexWithHeads E).powDefined (env "c" + env "d" * X) (env "p" + env "q") := by
      rw [hp, add_comm (p : ℂ) (env "q")]; exact L.pow.defined_add_int p hq
    refine ⟨⟨hF.1.1, hF.2.1, hnew⟩, ⟨hd, ?_⟩, ?_⟩
    · rw [hp]; exact L.pow.int_defined _ p hratio
    · rw [hproportional, hp, add_comm (p : ℂ)]
      rw [L.pow.pow_add_int _ _ p (L.pow.ne_zero _ _ hq)]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow]
      ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder_holds_complex :
    rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder.HoldsForAllExponentsWithHeads
      rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactorAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => proportional_binomial_order_holds E⟩

end OSR.Rubi
