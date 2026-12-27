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

/-- 1.2.1.7 #11: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.conditions
      rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.body
        rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.result
      rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hk1, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_real : rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_complex : rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.7 #12: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.conditions
      rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.body
        rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.result
      rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn3, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + c * v ^ 2) hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_real : rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.7 #13: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.conditions
      rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.body
        rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.result
      rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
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

theorem rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction_holds_real : rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction_holds_complex : rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule013QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.7 #14: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions
      rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body
        rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result
      rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "f" = f, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hk1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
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

theorem rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
