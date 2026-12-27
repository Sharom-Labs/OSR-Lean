module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.RationalHalfAngle
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The unsquared half-angle coordinate avoids the removable `0/0` of the printed coordinate. -/
def rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm : CalculusRule :=
  rationalHalfAngleRule rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution fun c s =>
    .pow (.app2 .mul
      (.app2 .root (.app2 .mul (.var "g") c) (.int 2))
      (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.int 2))) (.int (-1))

private theorem sqrt_cos_sin_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.conditions
      rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.body
      rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.result
      rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.integrals
      rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := right_ne_zero_of_mul
    (L.ne_zero_of_root_ne_zero hx.1.1 (left_ne_zero_of_mul hx.2))
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  generalize I.root (g*I.cos (e+f*x)) 2 * I.root (a+b*I.sin (e+f*x)) 2 = r at hx ⊢
  field_simp [hx.2]

/-- At `a=2, b=f=1, g=-1, e=π, x=0`, both radicands are positive and the new coordinate is -1. -/
theorem rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm_holds_real :
    rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponents .real :=
  sqrt_cos_sin_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

/-- At `a=2, b=f=1, g=-1, e=π, x=0`, both radicands are positive and the new coordinate is -1. -/
theorem rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm_holds_complex :
    rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  sqrt_cos_sin_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
