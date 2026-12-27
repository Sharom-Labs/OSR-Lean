module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Instance: `a=b=c=1` at `x=0`. -/
theorem rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution_holds_complex :
    rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.substitution_holds_of_symbolic_derivative _ _ rfl rfl (by decide)
    fun env hc t hF _ => ?_
  simp only [rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let Q := a + b * t + c * t ^ 2
  let S := FieldInterpretation.complex.root Q 2
  let N := b + 2 * c * t
  have hs : S ^ 2 = Q := InterpretationLaws.complex.root_sq _ hF.1
  have hS : S ≠ 0 := hF.2
  have hQ : Q ≠ 0 := hs ▸ pow_ne_zero 2 hS
  have hP : 4 * c + -(N * S⁻¹) ^ 2 ≠ 0 := by
    intro h
    apply hc
    have hd : (4 * c + -(N * S⁻¹) ^ 2) * S ^ 2 = 4 * c * Q - N ^ 2 := by
      rw [← hs]; field_simp; ring
    rw [h, zero_mul] at hd
    dsimp [Q, N, a, b, c] at hd
    linear_combination hd
  refine ⟨⟨hF, hQ⟩, by simpa only [neg_one_mul] using hP, ?_⟩
  simp [productOmittingOne, sumOmittingZero, powerOmittingTrivialExponent, variableExpression, integerExpression,
    Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression]
  read_derived
  rw [show env "b" + env "c" * (2 * t) = N by dsimp [N,b,c]; ring]
  change S⁻¹ = 2 * ((4 * c + -(N * S⁻¹) ^ 2)⁻¹ *
    (2 * c * S⁻¹ + N * (-1 * (S ^ 2)⁻¹ * (2⁻¹ * (S * Q⁻¹) * N))))
  generalize hN : (4 * c + -(N * S⁻¹) ^ 2) = P at hP ⊢
  have eqP : P * S ^ 2 = 4 * c * Q - N ^ 2 := by
    rw [← hN, ← hs]; field_simp; ring
  rw [← hs] at eqP ⊢
  field_simp
  linear_combination eqP

end OSR.Rubi
