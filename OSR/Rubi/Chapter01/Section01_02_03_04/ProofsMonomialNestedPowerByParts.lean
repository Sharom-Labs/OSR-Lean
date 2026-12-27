module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.NestedMonomialPrimitive
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts

@[expose] public noncomputable section

/-! # Reduce the binomial-weighted nested monomial without power splitting -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def binomialNestedMonomialBase : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))

def binomialNestedMonomialCorrection : Expr :=
  .app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q")

def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts : CalculusRule :=
  let src := rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting
  let invD := Expr.pow weightedNestedMonomialDivisor (.int (-1))
  { src with
    id := "integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts"
    conditions := [.eq (.var "a") (.int 0), .eq (.var "c") (.int 0), .ne weightedNestedMonomialDivisor (.int 0)]
    result := .app2 .sub (.app2 .mul (.app2 .mul (.var "x") src.body) invD)
      (.app2 .mul (.app2 .mul binomialNestedMonomialCorrection invD) (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul src.body (.pow (.var "x") (.var "n")))
      (.pow binomialNestedMonomialBase (.int (-1))))]
    offCutComplex := []
    description := "Integrate the nested monomial part and differentiate the binomial weight" }

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts_holds_complex :
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts,
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, weightedNestedMonomialDivisor,
    binomialNestedMonomialBase, binomialNestedMonomialCorrection, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hc, hs⟩ := hc
  simp [ha, hc, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  have hW := hasDerivAt_weighted_nested_monomial_pow K ht.1.1 ht.2.1.1 ht.2.2
  have hv := hasDerivAt_monomial_primitive (K.ne_zero _ _ ht.1.1) hs hW
  have hU := ((K.hasDerivAt_pow_div ht.1.2.1).const_mul (env "e")).const_add (env "d")
  have hQ := K.hasDerivAt_comp_div (f := fun v => env "d" + env "e" * PowerExtension.complex.pow v (env "n")) ht.1.2.2 hU
  refine ⟨hF.mono (fun _ h => ⟨⟨h, h.1.2.1⟩, h.1.2.1, Or.inl (K.ne_zero _ _ h.1.2.2)⟩), fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact hF.mono fun _ h => ⟨h, Or.inl hs⟩
  · let coeff := env "e" * env "n" * env "q" * (1 + (env "m" + env "mn" * env "p"))⁻¹
    refine hasDerivAt_congr_of_forall_eq ((hv.fun_mul hQ).fun_sub (hΦ.mul_const coeff)) (fun v => ?_) ?_
    all_goals simp only [coeff]
    · ring
    · field_simp [K.ne_zero _ _ ht.1.1, K.ne_zero _ _ ht.1.2.2, hs]
      ring

def binomialNestedMonomialSample (k : String) : ℂ :=
  if k = "a" ∨ k = "c" then 0 else if k = "b" ∨ k = "n" then -1 else if k = "p" then -2
  else if k = "m" ∨ k = "d" then 2 else 1

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts_instance :
    let r := rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex binomialNestedMonomialSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex binomialNestedMonomialSample r.body := by
  norm_num [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingMonomialByParts,
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, weightedNestedMonomialDivisor,
    binomialNestedMonomialSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

end OSR.Rubi
