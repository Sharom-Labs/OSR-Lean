module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Quadratic weights in quartic power recurrences -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the scalar divisors and the domain of the written powers are needed. -/
def rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:23"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.conditions
      rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.body
        rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.result
      rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors, rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hn3, hpn⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_real : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_complex : rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule030QuadraticBinomialTimesQuarticTrinomialPowerReductionAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Only the scalar divisors and the domain of the written powers are needed. -/
def rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors : CalculusRule := { rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:24"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.conditions
      rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.body
        rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.result
      rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors, rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn2, hpn⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_real : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_complex : rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule031QuadraticBinomialTimesQuarticBinomialPowerReductionAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
