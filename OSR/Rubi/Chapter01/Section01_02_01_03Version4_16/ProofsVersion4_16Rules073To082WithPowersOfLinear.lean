module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRules054To066OfLinearAndQuadraticPowerByReduction
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #73: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, -, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.1.3 #74: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule074LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.1.3 #75: raising `m` by 1. -/
theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule075LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #81: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.body
        rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.result
      rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn3 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule081LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.3 #82: splitting into two integrals. -/
theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body
        rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule082LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution]) (by simp)
    rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule077LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution, rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution]) (by simp)
    rubi01_02_01_03Rule060LinearOverProductOfSqrtXAndSqrtQuadraticSubstitution_holds_real_integer_exponents
