module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor

@[expose] public noncomputable section

/-! # Integrate a monomial under a power without splitting branches -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the nested power intact: its logarithmic derivative does not depend on the branch. -/
theorem hasDerivAt_nested_monomial_pow {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {t b m p : 𝕜} (hm : P.powDefined t m) (hp : P.powDefined (b * P.pow t m) p) :
    HasDerivAt (fun v => P.pow (b * P.pow v m) p) (m * p * P.pow (b * P.pow t m) p / t) t := by
  have hz := K.ne_zero _ _ hp
  have h := K.hasDerivAt_comp_div (f := fun v => b * P.pow v m) hp ((K.hasDerivAt_pow_div hm).const_mul b)
  refine h.congr_deriv ?_
  field_simp [left_ne_zero_of_mul hz, right_ne_zero_of_mul hz, K.ne_zero _ _ hm]

/-- A constant logarithmic slope gives a primitive without selecting a new power branch. -/
theorem hasDerivAt_monomial_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {W : 𝕜 → 𝕜} {t s : 𝕜} (ht : t ≠ 0) (hs : 1 + s ≠ 0)
    (hW : HasDerivAt W (s * W t / t) t) :
    HasDerivAt (fun v => v * W v * (1 + s)⁻¹) (W t) t := by
  refine (((hasDerivAt_id' t).fun_mul hW).mul_const _).congr_deriv ?_
  field_simp [ht, hs]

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
    rubi01_02_03_01Rule011PowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := by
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
