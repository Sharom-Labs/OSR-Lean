module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineFactorsOfQuadraticPowers

@[expose] public section

/-!
# Replacements when both affine factors divide the quadratic

Keep the original powers separate. Their derivative coefficients collect the
quadratic order into each affine order, so no second-root divisor is needed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The primitive at a quadratic divisible by both affine factors. -/
def rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots : CalculusRule :=
  {rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .eq (.app2 .add (.var "m") (.var "p")) (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-2))) (.int 0)] }

private theorem apply_binomial_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.conditions rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.body
      rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.result := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots, rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, hg, h1, h2, hm, hn⟩ := hcs
  have hQ (y : 𝕜) : a + c * y ^ 2 =
      c / (e * g) * ((d + e * y) * (f + g * y)) := by
    have hd := quadratic_eq_affine_factors (a := a) (b := 0) (c := c) (d := d) (f := f) he hg (by linear_combination h1)
      (by linear_combination -c * h2) y
    simpa only [zero_mul, add_zero] using hd
  simp only [hQ] at hF ⊢
  obtain ⟨⟨hU, hV⟩, hP⟩ := hF
  have hN := hV.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  have hn' : n + p + 1 = -1 := by linear_combination hm - hn
  simpa [neg_mul] using K.primitive_at_two_affine_roots hg hm hn'
    hU.self_of_nhds hV.self_of_nhds hP.self_of_nhds

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots_holds_real :
    rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_primitive FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots_holds_complex :
    rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_primitive FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

private theorem apply_binomial_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.conditions rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.body
      rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.result rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, hg, h1, h2, hm⟩ := hcs
  have hQ (y : 𝕜) : a + c * y ^ 2 =
      c / (e * g) * ((d + e * y) * (f + g * y)) := by
    have hd := quadratic_eq_affine_factors (a := a) (b := 0) (c := c) (d := d) (f := f) he hg (by linear_combination h1)
      (by linear_combination -c * h2) y
    simpa only [zero_mul, add_zero] using hd
  simp only [hQ] at hF ⊢
  obtain ⟨⟨hU, hV⟩, hP⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ hj => ⟨by tauto, ?_⟩⟩
  have H := K.reduction_at_two_affine_roots he hm hU.self_of_nhds hV.self_of_nhds
    hP.self_of_nhds (by simpa [sub_eq_add_neg] using hj)
  simpa [sub_eq_add_neg] using H

theorem rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_01_02_09Rule068TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- At the reciprocal order and distinct second root, reduce to two affine reciprocals. -/
def rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot : CalculusRule :=
  {rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.id ++ "AtReciprocalOrderAwayFromSecondRoot"
    shape := .antiderivRec
    result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int (-1)))) (.app2 .add (.app2 .mul (.var "g") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "I2")))))
    integrals := [("I1", (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))),
      ("I2", (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "x"))) (.int (-1))))]
    conditions := [.ne (.var "e") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int 0), .eq (.var "m") (.int 1), .eq (.var "n") (.int (-1)), .eq (.var "p") (.int (-1))] }

private theorem apply_reciprocal_order {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.conditions rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.body
      rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.result rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot, rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, hroot, hdelta, rfl, rfl, rfl⟩ := hcs
  simp only [K.pow_neg_one, K.pow_one] at hF ⊢
  let U (y : 𝕜) := d + e * y
  let V (y : 𝕜) := f + g * y
  let Q (y : 𝕜) := a + c * y ^ 2
  let W (y : 𝕜) := -(c * d) + c * e * y
  let D : 𝕜 := -(c * d * g) + -(c * e * f)
  change D ≠ 0 at hdelta
  have hf (y : 𝕜) : e ^ 2 * Q y = U y * W y := by
    dsimp [U, Q, W]
    linear_combination hroot
  have hd (y : 𝕜) : g * W y - c * e * V y = D := by
    dsimp [W, V, D]
    ring
  obtain ⟨⟨hU, hV⟩, hQ⟩ := hF
  have hw : ∀ᶠ y in 𝓝 t, W y ≠ 0 := hQ.mono fun y hy => by
    intro hw
    have hqy : Q y ≠ 0 := K.ne_zero _ _ hy
    exact (mul_ne_zero (pow_ne_zero _ he) hqy) (by rw [hf, hw, mul_zero])
  refine ⟨⟨hV.mono (fun _ hx => Or.inr hx), hw.mono (fun _ hx => Or.inl hx)⟩,
    fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  have H := ((h₁.const_mul g).sub (h₂.const_mul (c * e))).const_mul (e ^ 2 * D⁻¹)
  convert H using 1
  · ext y
    simp [D, sub_eq_add_neg]
  · change U t * (V t)⁻¹ * (Q t)⁻¹ = e ^ 2 * D⁻¹ * (g * (V t)⁻¹ - c * e * (W t)⁻¹)
    have hv : V t ≠ 0 := K.ne_zero _ _ hV.self_of_nhds
    have hq : Q t ≠ 0 := K.ne_zero _ _ hQ.self_of_nhds
    field_simp [hv, hq, hw.self_of_nhds, hdelta]
    linear_combination -Q t * e ^ 2 * hd t - D * hf t

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot_holds_real :
    rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.HoldsForAllExponents .real :=
  apply_reciprocal_order FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot_holds_complex :
    rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtReciprocalOrderAwayFromSecondRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_reciprocal_order FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
