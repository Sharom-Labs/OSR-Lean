module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Instance: `a=b=c=d=e=1` at `x=0`. -/
theorem rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex :
    rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.substitution_holds_of_symbolic_derivative _ _ rfl rfl (by decide)
    fun env hc t hF _ => ?_
  simp only [rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let Q := a + b * t + c * t ^ 2
  let S := FieldInterpretation.complex.root Q 2
  let L := d + e * t
  let M := 2 * c * d + -1 * b * e
  let N := 2 * a * e + -1 * b * d + -1 * M * t
  let C := 4 * c * d ^ 2 + -1 * 4 * b * d * e + 4 * a * e ^ 2
  have hs : S ^ 2 = Q := InterpretationLaws.complex.root_sq _ hF.1
  have hS : S ≠ 0 := right_ne_zero_of_mul hF.2
  have hL : L ≠ 0 := left_ne_zero_of_mul hF.2
  have hQ : Q ≠ 0 := hs ▸ pow_ne_zero 2 hS
  have hd : 4 * a * c - b ^ 2 ≠ 0 := by
    intro h
    apply hc.1
    dsimp [a, b, c] at h
    linear_combination -h
  have hDisc : C * Q - N ^ 2 = L ^ 2 * (4 * a * c - b ^ 2) := by dsimp [C, Q, N, L, M]; ring
  have hClear : (C + -(N * S⁻¹) ^ 2) * S ^ 2 = C * Q - N ^ 2 := by
    rw [← hs]; field_simp; ring
  have hP : C + -(N * S⁻¹) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_mul, hDisc] at hClear
    exact mul_ne_zero (pow_ne_zero 2 hL) hd hClear.symm
  refine ⟨⟨⟨hF.1, hS⟩, hQ⟩, by simpa only [C, N, M, S, Q, a, b, c, d, e, neg_one_mul, neg_mul, one_mul] using hP, ?_⟩
  simp [productOmittingOne, sumOmittingZero, powerOmittingTrivialExponent, variableExpression, integerExpression,
    Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression]
  read_derived
  have hB : env "b" + env "c" * (2 * t) = b + 2 * c * t := by dsimp [b, c]; ring
  have hN : 2 * env "a" * env "e" + -(env "b" * env "d") +
      (env "b" * env "e" + -(2 * env "c" * env "d")) * t = N := by dsimp [N,M,a,b,c,d,e]; ring
  have hC : 4 * env "c" * env "d" ^ 2 + -(4 * env "b" * env "d" * env "e") +
      4 * env "a" * env "e" ^ 2 = C := by dsimp [C,a,b,c,d,e]; ring
  rw [hB, hN, hC]
  change S⁻¹ * L⁻¹ = -(2 * ((C + -(N * S⁻¹) ^ 2)⁻¹ *
    (-1 * M * S⁻¹ + N * (-1 * (S ^ 2)⁻¹ * (2⁻¹ * (S * Q⁻¹) * (b + 2 * c * t))))))
  generalize (C + -(N * S⁻¹) ^ 2) = P at hP hClear ⊢
  have eqD : C * Q - N ^ 2 = L * (2 * M * Q + N * (b + 2 * c * t)) := by
    dsimp [C, Q, N, L, M]; ring
  rw [eqD, ← hs] at hClear
  rw [← hs]
  field_simp
  linear_combination hClear

end OSR.Rubi
