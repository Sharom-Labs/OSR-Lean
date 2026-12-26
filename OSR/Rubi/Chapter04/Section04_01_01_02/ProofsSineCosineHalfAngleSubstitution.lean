module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.Toolkit.General
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The unsquared half-angle coordinate avoids the removable `0/0` of the printed coordinate. -/
def rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm : CalculusRule :=
  let R := rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitution
  let X := .var "x"
  let u := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") X))
  let S := .app1 .sin u
  let C := .app1 .cos u
  let Y := .app2 .mul (.app2 .add C S) (.pow (.app2 .add C (.app1 .neg S)) (.int (-1)))
  let Q := .app2 .add (.int 1) (.pow X (.int 2))
  let V := .pow Q (.int (-1))
  let Cos := .app2 .mul (.app2 .mul (.int 2) X) V
  let Sin := .app2 .mul (.app2 .add (.pow X (.int 2)) (.int (-1))) V
  let B := .app2 .mul
    (.app2 .root (.app2 .mul (.var "g") Cos) (.int 2))
    (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") Sin)) (.int 2))
  let K := .app2 .mul (.int 2) (.pow (.var "f") (.int (-1)))
  { R with
    id := R.id ++ "HalfAngleForm"
    conditions := [.ne (.var "f") (.int 0)]
    result := .app2 .mul K (.var "I1")
    integrals := [("I1", .app2 .mul V (.pow B (.int (-1))))]
    substs := [("I1", Y)]
    description := "Use the unsquared half-angle coordinate, preserving both input square roots" }

private theorem half_angle_coordinate_values {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (s c f : 𝕜) (hsc : s^2+c^2=1) (h : c^2-s^2 ≠ 0) (hf : f ≠ 0) :
    let A := c+s
    let B := c+-s
    let Y := A*B⁻¹
    let Q := 1+Y^2
    let dy := (-s*(2⁻¹*f)+c*(2⁻¹*f))*B⁻¹ + A*(-1*B^(-2:ℤ)*(-s*(2⁻¹*f) + -(c*(2⁻¹*f))))
    B ≠ 0 ∧ Q ≠ 0 ∧ (2*Y)*Q⁻¹ = c^2-s^2 ∧ (Y^2 + -1)*Q⁻¹ = 2*s*c ∧ dy = 2⁻¹*f*Q ∧ dy ≠ 0 := by
  intro A B Y Q dy
  have hAB : A*B = c^2-s^2 := by dsimp [A, B]; ring
  have hB : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ h)
  have hQ : Q = 2*(B^2)⁻¹ := by dsimp [Q, Y]; field_simp; dsimp [A, B]; linear_combination 2*hsc
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hB))
  have hy : dy = 2⁻¹*f*Q := by
    dsimp only [dy]
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    dsimp [A, B]
    linear_combination 2*hsc
  refine ⟨hB, hQ0, ?_, ?_, hy, by rw [hy]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) hf) hQ0⟩
  · rw [hQ]
    dsimp only [Y]
    field_simp
    exact hAB
  · rw [hQ]
    dsimp only [Y]
    field_simp
    dsimp [A, B]
    ring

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
  simp only [rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm] at hc ht ⊢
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
  have H := half_angle_coordinate_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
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
    rubi04_01_01_02Rule031OneOverProductOfSqrtCosAndSqrtOfLinearInSinSubstitutionHalfAngleForm.HoldsForAllExponents .complex :=
  sqrt_cos_sin_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
