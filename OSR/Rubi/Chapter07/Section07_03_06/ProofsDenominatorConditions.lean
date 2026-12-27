module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.6 #69, #71 and #73 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower

/-- Rubi 4.17.3.0 7.3.6 #69, with the conditions on its denominators only: only `a^2 c + d = 0` and `n^2 - 4 (p + 1)^2 ≠ 0` is left. -/
def rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction with
  id := rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.6 #69, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0), .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0)] }

theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.conditions
      rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.body rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.result
      rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions, rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn2⟩ := hcs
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

theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_real : rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_complex : rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule069QuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- Rubi 4.17.3.0 7.3.6 #71, with the conditions on its denominators only: only `a^2 c + d = 0` and `n^2 - 4 (p + 1)^2 ≠ 0` is left. -/
def rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction with
  id := rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.6 #71, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0), .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0)] }

theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.conditions
      rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.body rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.result
      rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions, rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn2⟩ := hcs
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

theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_real : rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_complex : rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule071XTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex

/-- Rubi 4.17.3.0 7.3.6 #73, with the conditions on its denominators only: only `a^2 c + d = 0` and `n^2 - 4 (p + 1)^2 ≠ 0` is left. -/
def rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction with
  id := rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.6 #73, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0), .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0)] }

theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.conditions
      rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.body rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.result
      rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions, rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn2⟩ := hcs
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

theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_real : rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_complex : rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_06Rule073XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    TrigAndExpLaws.complex

end OSR.Rubi
