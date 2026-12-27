module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NestedMonomialPrimitive

@[expose] public noncomputable section

/-! # Integrate a monomial under a power without splitting branches -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Neither a logarithm of the coefficient nor a power of a separately extracted monomial is needed. -/
def rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  { rubi01_02_03_01Rule011PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := [.eq (.var "a") (.int 0), .eq (.var "c") (.int 0),
      .ne (.app2 .add (.int 1) (.app2 .mul (.var "mn") (.var "p"))) (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.body)
      (.pow (.app2 .add (.int 1) (.app2 .mul (.var "mn") (.var "p"))) (.int (-1)))
    integrals := []
    offCutComplex := []
    description := "Integrate the remaining monomial without splitting its power" }

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive, rubi01_02_03_01Rule011PowerOfXPowerSumRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hc, hs⟩ := hc
  simp [ha, hc, -eventually_and] at hF ⊢
  have h := hF.self_of_nhds
  exact ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hs⟩),
    hasDerivAt_monomial_primitive (K.ne_zero _ _ h.1.1) hs (hasDerivAt_nested_monomial_pow K h.1.1 h.2)⟩

def nestedMonomialPowerSample (k : String) : ℂ :=
  if k = "a" ∨ k = "c" then 0 else if k = "b" ∨ k = "n" then -1 else if k = "p" then -2 else 1

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex nestedMonomialPowerSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex nestedMonomialPowerSample r.body := by
  norm_num [rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive, rubi01_02_03_01Rule011PowerOfXPowerSumRewriting,
    nestedMonomialPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  exact ⟨-2, by norm_num⟩

end OSR.Rubi
