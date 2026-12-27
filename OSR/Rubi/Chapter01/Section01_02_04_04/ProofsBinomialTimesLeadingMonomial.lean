module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_04.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.NestedMonomialPrimitive

@[expose] public noncomputable section

/-! # Integrate the two terms of a binomial times the leading monomial power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def leadingMonomialBinomialSlope : Expr := .app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))

def leadingMonomialBinomialDivisor (shift : Expr) : Expr :=
  .app2 .add (.int 1) (.app2 .add leadingMonomialBinomialSlope shift)

def rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  let W := Expr.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.var "p"))
  let D := leadingMonomialBinomialDivisor (.int 0)
  let Dq := leadingMonomialBinomialDivisor (.var "q")
  let term := fun c U d => Expr.app2 .mul (.app2 .mul (.app2 .mul (.var "x") U) (.pow d (.int (-1)))) c
  { rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := [.eq (.var "b") (.int 0), .eq (.var "c") (.int 0), .ne D (.int 0), .ne Dq (.int 0)]
    result := .app2 .add (term (.var "A") W D) (term (.var "B") (.app2 .mul W (.pow (.var "x") (.var "q"))) Dq)
    integrals := []
    offCutComplex := []
    description := "Integrate the two monomials without splitting the nested power" }

theorem rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive,
    rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewriting, leadingMonomialBinomialDivisor,
    leadingMonomialBinomialSlope, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    -eventually_and] at hc hF ⊢
  obtain ⟨hb, hc, hs, hsq⟩ := hc
  simp [hb, hc, -eventually_and] at hF ⊢
  have ht := hF.self_of_nhds
  have hW := hasDerivAt_weighted_nested_monomial_pow K ht.1.1 ht.2.1.1.1 ht.2.2
  let W : ℂ → ℂ := fun v => PowerExtension.complex.pow v (env "m") *
    PowerExtension.complex.pow (env "a" * PowerExtension.complex.pow v (env "j")) (env "p")
  let s := env "m" + env "j" * env "p"
  have hQ := K.hasDerivAt_pow_div ht.1.2
  have hWQ : HasDerivAt (fun v => W v * PowerExtension.complex.pow v (env "q"))
      ((s + env "q") * (W t * PowerExtension.complex.pow t (env "q")) / t) t := by
    refine (hW.fun_mul hQ).congr_deriv ?_
    dsimp [W, s]
    ring
  have hn := K.ne_zero _ _ ht.1.1
  have h1 := hasDerivAt_monomial_primitive hn hs hW
  have h2 := hasDerivAt_monomial_primitive hn hsq hWQ
  refine ⟨hF.mono (fun _ hv => ⟨⟨⟨hv.1.1, hv.2.1.1.1, hv.2.2⟩, Or.inl hs⟩,
    ⟨⟨⟨hv.1.1, hv.2.1.1.1, hv.2.2⟩, hv.1.2⟩, Or.inl hsq⟩⟩), ?_⟩
  refine hasDerivAt_congr_of_forall_eq ((h1.mul_const (env "A")).fun_add (h2.mul_const (env "B"))) (fun v => ?_) ?_
  · simp [W, s]
  · dsimp [W]
    ring

def leadingMonomialBinomialSample (k : String) : ℂ :=
  if k = "b" ∨ k = "c" then 0 else 1

theorem rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialBinomialSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialBinomialSample r.body := by
  norm_num [rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewritingMonomialPrimitive,
    rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewriting, leadingMonomialBinomialSlope,
    leadingMonomialBinomialDivisor, leadingMonomialBinomialSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
