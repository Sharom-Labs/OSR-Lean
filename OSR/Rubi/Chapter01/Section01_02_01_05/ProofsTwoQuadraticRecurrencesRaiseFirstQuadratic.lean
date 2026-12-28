module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuadraticPowers

@[expose] public section
noncomputable section

/-! # Recurrences for two powered quadratics at the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]


/-- Restrict the recurrence only at zeros of the written scalar divisors. -/
def rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction with
  id := "integration.rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:16"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }


theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.body rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.result
      rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw3 hz1 hz2
  grind

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule026TwoQuadraticPowersTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Restrict the recurrence only at zeros of the written scalar divisors. -/
def rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction with
  id := "integration.rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:18"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }


theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.conditions
      rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.body rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.result
      rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors, rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_05Rule028QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
