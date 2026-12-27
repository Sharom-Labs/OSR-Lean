module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
public import OSR.Toolkit.RationalHalfAngle
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm : CalculusRule :=
  { rationalSineHalfAngleRule rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution (fun s =>
      .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m"))
        (.pow (.app2 .mul (.var "d") s) (.var "n"))) with excluded := [] }

private theorem sine_power_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.conditions
      rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.body
      rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.result
      rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.integrals
      rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "m" = m at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx.2)
  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp [u] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hC, ⟨hQ, ⟨hQ, hx.1⟩, hQ, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (I.sin u * (I.cos u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- Instance: `a=b=d=f=1, e=π/4, x=0, m=n=1/2`. -/
theorem rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm_holds_complex :
    rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionHalfAngleForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  sine_power_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
