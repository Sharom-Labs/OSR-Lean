module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
public import OSR.Toolkit.RationalHalfAngle
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rational half-angle substitution without splitting either powered base. -/
def rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm (fun _ s =>
      .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m"))
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") s)) (.var "n")))
        (.app2 .add (.var "A") (.app2 .mul (.var "B") s))) with
    shape := .antiderivSubst
    conditions := rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm.conditions.take 2 ++ [.ne (.var "f") (.int 0)] }

private theorem opposed_sine_powers_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.conditions
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.body
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.result
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.integrals
      rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm, rationalHalfAngleRule] at hc ht ⊢
  simp only [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "m" = m at *
  obtain ⟨hbal, hsq, hf⟩ := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := by
    intro hz
    let z := I.sin (e+f*x)
    have hz2 : z^2 = 1 := by simpa [z, hz] using L.fn.sq (e+f*x)
    have ha := L.pow.ne_zero _ _ hx.1
    have hc' := L.pow.ne_zero _ _ hx.2
    change a + b * z ≠ 0 at ha
    change c + d * z ≠ 0 at hc'
    have he : (a + b*z) * (a - b*z) = 0 := by
      linear_combination hsq - b^2 * hz2
    have ha' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)
    have hb : b ≠ 0 := by intro h; exact ha (by simp [h, ha'])
    have hbc : b * (c + d*z) = 0 := by linear_combination hbal - d * ha'
    exact hc' ((mul_eq_zero.mp hbc).resolve_left hb)
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, _, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1⟩, hQ, hx.2⟩, hQ⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- Instance: `a=b=c=f=A=1`, `d=−1`, `B=e=x=0`, `m=1`, `n=−2`. -/
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm_holds_complex :
    rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  opposed_sine_powers_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

/-- The rational residual retains both real power bases. -/
theorem rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm_holds_real :
    rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  opposed_sine_powers_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

end OSR.Rubi
