module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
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
def rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int 0), .eq (.app2 .add (.var "m") (.var "p")) (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-2))) (.int 0)] }

private theorem apply_trinomial_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots.conditions rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots.body
      rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots.result := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, hg, h1, h2, hm, hn⟩ := hcs
  have hQ (y : 𝕜) : a + b * y + c * y ^ 2 =
      c / (e * g) * ((d + e * y) * (f + g * y)) := by
    exact quadratic_eq_affine_factors he hg (by linear_combination h1) (by linear_combination h2) y
  simp only [hQ] at hF ⊢
  obtain ⟨⟨hU, hV⟩, hP⟩ := hF
  have hN := hV.mono fun _ hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  have hn' : n + p + 1 = -1 := by linear_combination hm - hn
  simpa [neg_mul] using K.primitive_at_two_affine_roots hg hm hn'
    hU.self_of_nhds hV.self_of_nhds hP.self_of_nhds

theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_trinomial_primitive FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_trinomial_primitive FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The primitive at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .eq (.app2 .add (.var "m") (.var "p")) (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (-2))) (.int 0)] }

private theorem apply_binomial_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.conditions rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.body
      rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.result := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_primitive FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_primitive FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

private theorem apply_trinomial_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.conditions rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.body
      rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.result rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨he, hg, h1, h2, hm⟩ := hcs
  have hQ (y : 𝕜) : a + b * y + c * y ^ 2 =
      c / (e * g) * ((d + e * y) * (f + g * y)) := by
    exact quadratic_eq_affine_factors he hg (by linear_combination h1) (by linear_combination h2) y
  simp only [hQ] at hF ⊢
  obtain ⟨⟨hU, hV⟩, hP⟩ := hF
  have hM := hU.mono fun _ hx => K.defined_add_one hx
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ hj => ⟨by tauto, ?_⟩⟩
  have H := K.reduction_at_two_affine_roots he hm hU.self_of_nhds hV.self_of_nhds
    hP.self_of_nhds (by simpa [sub_eq_add_neg] using hj)
  simpa [sub_eq_add_neg] using H

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_trinomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule024TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_trinomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

private theorem apply_binomial_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.conditions rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.body
      rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.result rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots, rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule025TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_trinomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule028TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_trinomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule029TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction with
    id := rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "g")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_trinomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule034TwoLinearPowersTimesQuadraticPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_trinomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A one-residual recurrence at a quadratic divisible by both affine factors. -/
def rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots : CalculusRule :=
  {rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AtTwoAffineRoots"
    result := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1))) (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.var "p")) (.var "g")) (.var "I1")))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.ne (.var "e") (.int 0), .ne (.var "g") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_real :
    rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .real :=
  apply_binomial_reduction FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots_holds_complex :
    rubi01_02_01_04Version4_16Rule035TwoLinearPowersTimesQuadraticBinomialPowerReductionAtTwoAffineRoots.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| apply_binomial_reduction FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
