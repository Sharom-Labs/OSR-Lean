module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #63: rewriting as another integral. -/
theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body
        rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result
      rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn4, hn5, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 3 = w2 at *
  generalize hw3 : m + n + 4 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #62: raising `n` by 1. -/
theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body
        rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result
      rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn5, hn3, hn4, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 4 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
