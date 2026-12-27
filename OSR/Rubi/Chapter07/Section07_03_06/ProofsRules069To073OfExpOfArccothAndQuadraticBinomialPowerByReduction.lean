module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.3 #63: raising `p` by 1. -/
theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.conditions
      rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.body rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.result
      rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, hl1, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => n * I.fn UnaryOperation.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((hasDerivAt_fun_comp (f := fun v => (a * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction_holds_real : rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .real :=
  rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction_holds_complex : rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.3.3 #65: raising `p` by 1. -/
theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.conditions
      rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.body rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.result
      rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => n * I.fn UnaryOperation.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((hasDerivAt_fun_comp (f := fun v => (a * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_real : rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .real :=
  rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_complex : rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex

/-- 7.3.3 #67: raising `p` by 1. -/
theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.conditions
      rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.body rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.result
      rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(a) ^ 3 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hg4 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => n * I.fn UnaryOperation.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((hasDerivAt_fun_comp (f := fun v => (a * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn UnaryOperation.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + 2 * (p + 1) = w1 at *
  generalize hw2 : n ^ 2 + -(4 * (p + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_real : rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .real :=
  rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_complex : rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem Section07_03_06.rpow_three_halves_eq_sqrt_pow_three {y : ℝ} (h : 0 ≤ y) : y ^ (3 * 2⁻¹ : ℝ) = Real.sqrt y ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi
