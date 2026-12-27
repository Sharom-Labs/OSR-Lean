module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedLocallyConstantFactor
public import OSR.Toolkit.NestedMonomialPrimitive
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Integrate a power-weighted monomial under another power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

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
    rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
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

def weightedNestedMonomialSample (k : String) : ℂ :=
  if k = "a" ∨ k = "c" then 0 else if k = "b" ∨ k = "n" then -1 else if k = "p" then -2 else if k = "m" then 2 else 1

theorem rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex weightedNestedMonomialSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex weightedNestedMonomialSample r.body := by
  norm_num [rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive,
    rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting, weightedNestedMonomialDivisor,
    weightedNestedMonomialSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

end OSR.Rubi
