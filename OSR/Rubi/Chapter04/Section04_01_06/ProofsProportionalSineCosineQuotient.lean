module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def sineCosineDot : Expr := .app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))
def sineCosineSquareSum : Expr := .app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))
def sineCosineRatio : Expr := .app2 .mul sineCosineDot (.pow sineCosineSquareSum (.int (-1)))

/-- When the numerator is proportional to the denominator, the logarithm is unnecessary. -/
def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator : CalculusRule :=
  { rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm with
    id := "integration.rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator"
    result := .app2 .mul sineCosineRatio (.var "x")
    conditions := [.ne sineCosineSquareSum (.int 0),
      .eq (.app2 .mul (.var "A") sineCosineSquareSum) (.app2 .mul (.var "a") sineCosineDot),
      .eq (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.var "b") (.var "C"))] }

def rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator.heads : List HeadSemantics := []

theorem rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator_holds_complex :
    rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator.HoldsForAllExponentsWithHeads
      rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => by
    refine (InterpretationLaws.complexWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedFormAtProportionalNumerator,
      rubi04_01_06Rule024LinearInCosAndSinOverLinearInCosAndSinClosedForm, sineCosineRatio,
      sineCosineDot, sineCosineSquareSum] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨hs, hA, hBC⟩ := hc
    let k : ℂ := (env "b" * env "B" + env "c" * env "C") * (env "b" ^ 2 + env "c" ^ 2)⁻¹
    refine ⟨fun v => k * v, k, ((hasDerivAt_id' t).const_mul k).congr_deriv (mul_one k), ?_, .of_forall fun _ => ⟨hs, rfl⟩⟩
    have hF₀ := hF.self_of_nhds
    dsimp [k]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (env "d" + env "e" * t) = u,
      (FieldInterpretation.complex.withHeadInterpretation E).sin (env "d" + env "e" * t) = v at hF₀ ⊢
    generalize hD : env "a" + env "b" * u + env "c" * v = D at hF₀ ⊢
    field_simp [hs, hF₀]
    rw [← hD]
    linear_combination hA + (env "c" * u - env "b" * v) * hBC⟩

end OSR.Rubi
