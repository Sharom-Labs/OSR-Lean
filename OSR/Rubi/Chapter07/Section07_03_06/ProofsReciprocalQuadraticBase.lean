module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules007To088WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

/-! # Clear the denominator inside the powered quadratic base -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem reciprocal_quadratic_base {𝕜 : Type} [Field 𝕜]
    {x c d : 𝕜} (hx : x ^ 2 ≠ 0) : (d + c * x ^ 2) * (x ^ 2)⁻¹ = c + d * (x ^ 2)⁻¹ := by
  rw [add_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one, add_comm]

/-- Put the reciprocal over one denominator *before* taking the power. -/
def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase : CalculusRule :=
  let xx := .pow (.var "x") (.int 2)
  let base := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "c") xx)) (.pow xx (.int (-1)))
  let weight := .app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))
  { rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase"
    conditions := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.var "u") (.pow base (.var "p"))) weight)]
    description := "Clear the reciprocal inside the power without a coefficient link" }

private theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase, rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hx, hp⟩, hA⟩ := hF
  rw [reciprocal_quadratic_base hx]
  exact ⟨⟨⟨hx, hp⟩, hA⟩, rfl⟩

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase_holds_real :
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase.HoldsForAllExponents .real :=
  rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase_holds_of_laws .real

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase_holds_complex :
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithUnsplitReciprocalBase_holds_of_laws .complex

/-- Put the reciprocal over one denominator *before* taking the power. -/
def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase : CalculusRule :=
  let xx := .pow (.var "x") (.int 2)
  let base := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "c") xx)) (.pow xx (.int (-1)))
  let weight := .app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))
  { rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor with
    id := "integration.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase"
    conditions := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow base (.var "p"))) weight)]
    description := "Clear the reciprocal inside the power without a coefficient link" }

/-- No registered heads occur in this rule. -/
def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase.heads : List HeadSemantics := []

private theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase_holds_of_laws
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.same_integral (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase, rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor, rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hu, hx, hp⟩, hA⟩ := hF
  rw [reciprocal_quadratic_base hx]
  exact ⟨⟨⟨hu, hx, hp⟩, hA⟩, rfl⟩

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase.heads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase.heads], fun E _ =>
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase_holds_of_laws (.realWithHeads E)⟩

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase.heads rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase.heads], fun E _ =>
    rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactorWithUnsplitReciprocalBase_holds_of_laws (.complexWithHeads E)⟩

end OSR.Rubi
