module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.NestedMonomialPrimitive

@[expose] public noncomputable section

/-! # Differentiate the binomial factor when a trinomial has only one term -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def loneMonomialBinomialBase : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))

def loneMonomialBinomialDivisor (k : String) : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.var k) (.var "p"))

def loneMonomialBinomialByParts (src : CalculusRule) (name k : String) (cs : List Condition) : CalculusRule :=
  let invD := Expr.pow (loneMonomialBinomialDivisor k) (.int (-1))
  let w := Expr.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q")
  { src with
    id := name
    conditions := cs ++ [.ne (loneMonomialBinomialDivisor k) (.int 0)]
    result := .app2 .sub (.app2 .mul (.app2 .mul (.var "x") src.body) invD)
      (.app2 .mul (.app2 .mul w invD) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul src.body (.pow (.var "x") (.var "n")))
      (.pow loneMonomialBinomialBase (.int (-1))))]
    offCutComplex := []
    description := "Integrate the unsplit monomial power and differentiate the binomial factor" }

private theorem lone_monomial_binomial_derivative (b d e k n p q t : ℂ)
    (hK : PowerExtension.complex.powDefined t k)
    (hN : PowerExtension.complex.powDefined t n)
    (hP : PowerExtension.complex.powDefined (b * PowerExtension.complex.pow t k) p)
    (hQ : PowerExtension.complex.powDefined (d + e * PowerExtension.complex.pow t n) q)
    (hS : 1 + k * p ≠ 0) (Φ : ℂ → ℂ)
    (hΦ : HasDerivAt Φ
      (PowerExtension.complex.pow (d + e * PowerExtension.complex.pow t n) q *
        PowerExtension.complex.pow (b * PowerExtension.complex.pow t k) p * PowerExtension.complex.pow t n *
          (d + e * PowerExtension.complex.pow t n)⁻¹) t) :
    HasDerivAt (fun v => v * (PowerExtension.complex.pow (d + e * PowerExtension.complex.pow v n) q *
      PowerExtension.complex.pow (b * PowerExtension.complex.pow v k) p) * (1 + k * p)⁻¹ - e * n * q * (1 + k * p)⁻¹ * Φ v)
      (PowerExtension.complex.pow (d + e * PowerExtension.complex.pow t n) q *
        PowerExtension.complex.pow (b * PowerExtension.complex.pow t k) p) t := by
  have K := PowerDerivativeLaws.complex
  have h := hasDerivAt_monomial_primitive (K.ne_zero _ _ hK) hS (hasDerivAt_nested_monomial_pow K hK hP)
  have hU := ((K.hasDerivAt_pow_div hN).const_mul e).const_add d
  have hB := K.hasDerivAt_comp_div (f := fun v => d + e * PowerExtension.complex.pow v n) hQ hU
  refine hasDerivAt_congr_of_forall_eq ((h.fun_mul hB).fun_sub (hΦ.mul_const (e * n * q * (1 + k * p)⁻¹))) (fun v => ?_) ?_
  · ring
  · field_simp [K.ne_zero _ _ hK, K.ne_zero _ _ hQ, hS]
    ring

def rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts : CalculusRule :=
  loneMonomialBinomialByParts rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting
    "integration.rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts" "mn2"
    [.eq (.var "a") (.int 0), .eq (.var "b") (.int 0)]

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts_holds_complex :
    rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting, loneMonomialBinomialByParts, loneMonomialBinomialBase, loneMonomialBinomialDivisor,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hz, hS⟩ := hc
  simp [ha, hz, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  refine ⟨hF.mono (fun _ h => ⟨⟨h, h.1.1⟩, h.1.1, Or.inl (K.ne_zero _ _ h.1.2)⟩), fun Φ hΦ =>
    ⟨hF.mono (fun _ h => ⟨h, Or.inl hS⟩), ?_⟩⟩
  exact lone_monomial_binomial_derivative _ _ _ _ _ _ _ _ ht.2.1.2 ht.1.1 ht.2.2 ht.1.2 hS _ hΦ

def loneMonomialBinomialSample055 (k : String) : ℂ :=
  if k = "a" ∨ k = "b" then 0 else if k = "c" ∨ k = "n" then -1 else if k = "p" then -2 else if k = "d" then 2 else if k = "mn2" then 2 else 1

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts_instance :
    let r := rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex loneMonomialBinomialSample055 c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex loneMonomialBinomialSample055 r.body := by
  norm_num [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingMonomialByParts, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting, loneMonomialBinomialByParts, loneMonomialBinomialDivisor,
    loneMonomialBinomialSample055, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

def rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts : CalculusRule :=
  loneMonomialBinomialByParts rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting
    "integration.rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts" "mn"
    [.eq (.var "a") (.int 0), .eq (.var "c") (.int 0)]

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts_holds_complex :
    rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting, loneMonomialBinomialByParts, loneMonomialBinomialBase, loneMonomialBinomialDivisor,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hz, hS⟩ := hc
  simp [ha, hz, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  refine ⟨hF.mono (fun _ h => ⟨⟨h, h.1.1⟩, h.1.1, Or.inl (K.ne_zero _ _ h.1.2)⟩), fun Φ hΦ =>
    ⟨hF.mono (fun _ h => ⟨h, Or.inl hS⟩), ?_⟩⟩
  exact lone_monomial_binomial_derivative _ _ _ _ _ _ _ _ ht.2.1.1 ht.1.1 ht.2.2 ht.1.2 hS _ hΦ

def loneMonomialBinomialSample058 (k : String) : ℂ :=
  if k = "a" ∨ k = "c" then 0 else if k = "b" ∨ k = "n" then -1 else if k = "p" then -2 else if k = "d" then 2 else 1

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts_instance :
    let r := rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex loneMonomialBinomialSample058 c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex loneMonomialBinomialSample058 r.body := by
  norm_num [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting, loneMonomialBinomialByParts, loneMonomialBinomialDivisor,
    loneMonomialBinomialSample058, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

end OSR.Rubi
