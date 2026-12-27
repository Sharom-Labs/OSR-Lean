module

public import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsMonomialNestedPower
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedLocallyConstantFactor

@[expose] public noncomputable section

/-! # Integrate a power-weighted monomial under another power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem hasDerivAt_weighted_nested_monomial_pow {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {t b m n p : 𝕜} (hm : P.powDefined t m) (hn : P.powDefined t n)
    (hp : P.powDefined (b * P.pow t n) p) :
    let W := fun v => P.pow v m * P.pow (b * P.pow v n) p
    HasDerivAt W ((m + n * p) * W t / t) t := by
  refine ((K.hasDerivAt_pow_div hm).fun_mul (hasDerivAt_nested_monomial_pow K hn hp)).congr_deriv ?_
  dsimp only
  ring

def weightedNestedMonomialDivisor : Expr :=
  .app2 .add (.int 1) (.app2 .add (.var "m") (.app2 .mul (.var "mn") (.var "p")))

def rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  { rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := [.eq (.var "a") (.int 0), .eq (.var "c") (.int 0), .ne weightedNestedMonomialDivisor (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting.body)
      (.pow weightedNestedMonomialDivisor (.int (-1)))
    integrals := []
    offCutComplex := []
    description := "Integrate a weighted monomial without splitting its powers" }

theorem rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive,
    rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting, weightedNestedMonomialDivisor,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hc, hs⟩ := hc
  simp [ha, hc, -eventually_and] at hF ⊢
  have h := hF.self_of_nhds
  exact ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hs⟩),
    hasDerivAt_monomial_primitive (K.ne_zero _ _ h.1) hs (hasDerivAt_weighted_nested_monomial_pow K h.1 h.2.1.1 h.2.2)⟩

def weightedNestedMonomialSample := Function.update nestedMonomialPowerSample "m" 2

theorem rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex weightedNestedMonomialSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex weightedNestedMonomialSample r.body := by
  norm_num [rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive,
    rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting, weightedNestedMonomialDivisor,
    weightedNestedMonomialSample, nestedMonomialPowerSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

end OSR.Rubi
