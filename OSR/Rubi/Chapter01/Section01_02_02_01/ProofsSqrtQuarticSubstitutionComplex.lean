module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Instance: `b=c=1` at `x=1`. -/
theorem rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_complex :
    rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.substitution_holds_of_symbolic_derivative (n := "I1")
    (C := .int (-1)) (g := xOverSqrtOfQuarticBinomial) (H := reciprocalOfOneMinusBTimesXSquared) _ _ rfl rfl (by decide)
    fun env hc t hF _ => ?_
  simp only [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  let b := env "b"
  let c := env "c"
  let Q := b * t ^ 2 + c * t ^ 4
  let S := FieldInterpretation.complex.root Q 2
  have hs : S ^ 2 = Q := InterpretationLaws.complex.root_sq _ hF.1
  have hS : S ≠ 0 := hF.2
  have hQ : Q ≠ 0 := hs ▸ pow_ne_zero 2 hS
  have ht : t ≠ 0 := by
    intro h; exact hQ (by simp [Q, h])
  have hClear : (1 + -(b * (t * S⁻¹) ^ 2)) * S ^ 2 = c * t ^ 4 := by
    conv_rhs => rw [← show Q - b * t ^ 2 = c * t ^ 4 by dsimp [Q]; ring]
    rw [← hs]; field_simp; ring
  have hP : 1 + -(b * (t * S⁻¹) ^ 2) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hClear
    exact mul_ne_zero hc.2 (pow_ne_zero 4 ht) hClear.symm
  refine ⟨⟨hF, hQ⟩, by simpa only [b, c, S, Q, neg_one_mul, neg_mul, one_mul] using hP, ?_⟩
  simp [productOmittingOne, sumOmittingZero, powerOmittingTrivialExponent, variableExpression, integerExpression,
    Toolkit.productExpression, Toolkit.sumExpression, reciprocalExpression,
    bTimesXSquaredPlusCTimesXFourth, Toolkit.variableX]
  read_derived
  change S⁻¹ = -((1 + -(b * (t * S⁻¹) ^ 2))⁻¹ *
    (S⁻¹ + t * (-1 * (S ^ 2)⁻¹ * (2⁻¹ * (S * Q⁻¹) * (b * (2 * t) + c * (4 * t ^ 3))))))
  generalize (1 + -(b * (t * S⁻¹) ^ 2)) = P at hP hClear ⊢
  rw [← hs]
  field_simp
  dsimp [Q] at hs
  linear_combination 2 * hClear + 2 * hs

end OSR.Rubi
