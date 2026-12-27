module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedLocallyConstantFactor
public import OSR.Toolkit.RationalHalfAngle
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting (fun c s =>
      .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") c) (.var "p"))
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m")))
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") s)) (.var "n"))) with offCutComplex := [] }

private theorem three_trig_powers_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.conditions
      rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.body
      rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.result
      rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.integrals
      rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "c" = c, env "d" = d, env "p" = p, env "m" = m, env "n" = n at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := right_ne_zero_of_mul
    (L.pow.ne_zero _ _ hx.1.1)
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hQ, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- Instance: `a=b=c=f=p=1, d=g=-1, e=x=0, m=1/4, n=1/2`. -/
theorem rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm_holds_real :
    rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewritingHalfAngleForm.HoldsForAllExponents .real :=
  three_trig_powers_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

end OSR.Rubi
