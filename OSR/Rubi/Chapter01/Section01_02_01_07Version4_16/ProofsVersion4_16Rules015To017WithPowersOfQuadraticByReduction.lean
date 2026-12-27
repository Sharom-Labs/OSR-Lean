module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedVersion4_16Rules001To032
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.7List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.7 #15: raising `p` by 1. -/
theorem rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.conditions
      rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.body rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.result
      rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction_holds_real : rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.HoldsForAllExponents .real :=
  rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction_holds_complex : rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule015TwoQuadraticPowersTimesQuadraticReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.7 #16: raising `p` by 1. -/
theorem rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.conditions
      rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.body rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.result
      rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_real : rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule016TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.7 #17: raising `p` by 1. -/
theorem rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.conditions
      rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.body
        rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.result
      rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn3, hk1, hn4, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : a * c * e ^ 2 + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_real : rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_complex : rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule017QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
