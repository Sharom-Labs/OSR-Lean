module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRule004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NestedMonomialPrimitive
import OSR.Toolkit.SquareRootCalc

@[expose] public noncomputable section

/-! # Integrate the leading monomial term, keeping the root or power intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_weighted_inverse_monomial_root {t a m q : ℂ}
    (hm : PowerExtension.complex.powDefined t m) (hq : PowerExtension.complex.powDefined t q)
    (hr : FieldInterpretation.complex.rootDefined (a * PowerExtension.complex.pow t q) 2)
    (hn : FieldInterpretation.complex.root (a * PowerExtension.complex.pow t q) 2 ≠ 0) :
    let W := fun v => PowerExtension.complex.pow v m * (FieldInterpretation.complex.root (a * PowerExtension.complex.pow v q) 2)⁻¹
    HasDerivAt W ((m - q * (2 : ℂ)⁻¹) * W t / t) t := by
  have K := PowerDerivativeLaws.complex
  have R := SquareRootLaws.complex FieldInterpretation.complex.ext
  let A := a * PowerExtension.complex.pow t q
  let S := FieldInterpretation.complex.root A 2
  have hS : S ^ 2 = A := R.sq A hr
  have hA : A ≠ 0 := hS ▸ pow_ne_zero 2 hn
  have hQ := (K.hasDerivAt_pow_div hq).const_mul a
  have hR0 : HasDerivAt (fun u => FieldInterpretation.complex.root u 2) ((2 : ℂ)⁻¹ * S⁻¹) A := R.deriv A hr hA
  have hR := hR0.comp t hQ
  change HasDerivAt (fun v => FieldInterpretation.complex.root (a * PowerExtension.complex.pow v q) 2)
      ((2 : ℂ)⁻¹ * S⁻¹ * (a * (q * PowerExtension.complex.pow t q / t))) t at hR
  have hI := hR.inv hn
  refine ((K.hasDerivAt_pow_div hm).fun_mul hI).congr_deriv ?_
  change _ * S⁻¹ + _ * (-((2 : ℂ)⁻¹ * S⁻¹ * (a * (q * PowerExtension.complex.pow t q / t))) / S ^ 2) =
    (m - q * (2 : ℂ)⁻¹) * (PowerExtension.complex.pow t m * S⁻¹) / t
  have hEq : a * (q * PowerExtension.complex.pow t q / t) = q * A / t := by dsimp [A]; ring
  rw [hEq, ← hS]
  field_simp [K.ne_zero _ _ hm, hn]
  ring

def leadingMonomialDivisor004 : Expr := .app2 .add (.int 1) (.app2 .sub (.var "m") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))))

def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  { rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0), .ne leadingMonomialDivisor004 (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.body) (.pow leadingMonomialDivisor004 (.int (-1)))
    integrals := []
    offCutComplex := []
    description := "Integrate the leading monomial without splitting its power" }

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_holds_off_all_cuts :
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, leadingMonomialDivisor004, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨hb, hc, hS⟩ := hc
  simp [hb, hc, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  have hn := ht.2.2.elim id (K.ne_zero _ _)
  have h := hasDerivAt_weighted_inverse_monomial_root ht.1 ht.2.1.1.1.1 ht.2.1.2 hn
  exact ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hS⟩), hasDerivAt_monomial_primitive (K.ne_zero _ _ ht.1) hS h⟩

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_holds_off_all_cuts

def leadingMonomialSample004 (k : String) : ℂ :=
  if k = "b" ∨ k = "c" then 0 else 1

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample004 c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample004 r.body := by
  norm_num [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, leadingMonomialDivisor004, leadingMonomialSample004, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex,
    ComplexFunctions.sqrt, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, PowerDerivativeLaws.complex.pow_neg_one, Complex.cpow_neg_one]

def leadingMonomialDivisor020 : Expr := .app2 .add (.int 1) (.app2 .add (.var "m") (.app2 .mul (.var "q") (.var "p")))

def rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  { rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0), .ne leadingMonomialDivisor020 (.int 0)]
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewriting.body) (.pow leadingMonomialDivisor020 (.int (-1)))
    integrals := []
    offCutComplex := []
    description := "Integrate the leading monomial without splitting its power" }

theorem rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive, rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewriting, leadingMonomialDivisor020, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨hb, hc, hS⟩ := hc
  simp [hb, hc, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  have h := hasDerivAt_weighted_nested_monomial_pow K ht.1 ht.2.1.1.1 ht.2.2
  exact ⟨hF.mono (fun _ hv => ⟨hv, Or.inl hS⟩), hasDerivAt_monomial_primitive (K.ne_zero _ _ ht.1) hS h⟩

def leadingMonomialSample020 (k : String) : ℂ :=
  if k = "b" ∨ k = "c" then 0 else 1

theorem rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample020 c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample020 r.body := by
  norm_num [rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingMonomialPrimitive, rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewriting, leadingMonomialDivisor020, leadingMonomialSample020, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex,
    ComplexFunctions.sqrt, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, PowerDerivativeLaws.complex.pow_neg_one]

end OSR.Rubi
