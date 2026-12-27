module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SharedIntegrals

/-!
# Reductions and integration by parts without the selection tests

Rubi 4.17.3.0 7.3.4 #5, #7, #8, #9, #10, #49, #50, #97, #98 and #103 and the unreleased rules #148, #149, #150, #151, #152 and #153 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.4 #97, without its selection tests: only `c^2 d + e = 0` is left. -/
def rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01 with
  id := rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #97, without its selection tests"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.conditions
      rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.body rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.result
      rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions, rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬x = 0 ∨ P.powDefined (d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbai] with x hba hbb hbc hbd hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z2 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z2 = z2 at *
  have hbda_t : t ≠ 0 := by
    rintro rfl
    simp at hbda0
  field_simp
  subst hz2
  grind

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions_holds_real : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions_holds_complex : rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule097PowerOfLinearInArctanhOverProductOfXSquaredAndSqrtQuadraticBinomialReductionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Rubi 4.17.3.0 7.3.4 #103, without its selection tests: only `c^2 d + e = 0` is left. -/
def rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01 with
  id := rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #103, without its selection tests"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)] }

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.conditions
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.body rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.result
      rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions, rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have he1 := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_real : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_complex : rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #5, without its selection tests: only `c^2 d^2 - e^2 = 0` is left. -/
def rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01 with
  id := rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #5, without its selection tests"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)] }

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.conditions
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.result
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions, rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  have he1 := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_real : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_complex : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithoutSelectionConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #7, without its selection tests: no condition is left. -/
def rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts with
  id := rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #7, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.result rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #8, without its selection tests: no condition is left. -/
def rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts with
  id := rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #8, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.result rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #9, without its selection tests: no condition is left. -/
def rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
  id := rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #9, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.result rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") * (env "a" + (env "b" * I.fn
      .arctanh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #10, without its selection tests: no condition is left. -/
def rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
  id := rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #10, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.result rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2
          .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") := by
      tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow
      (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" *
      I.fn .arctanh ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z6 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have q6 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q6
  have q2 : x ≠ 0 := right_ne_zero_of_mul q6
  have e6 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 ((sub_eq_add_neg _ _).trans
      (e6.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #49, without its selection tests: no condition is left. -/
def rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts with
  id := rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #49, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.result rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #50, without its selection tests: no condition is left. -/
def rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts with
  id := rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #50, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.result rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #98, without its selection tests: only `c^2 d + e = 0` is left. -/
def rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReduction with
  id := rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #98, without its selection tests"
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0))] }

theorem rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.conditions rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.body rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.result rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions, rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, rootExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hq1 := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => H1 (by linear_combination c * h)
  have hn2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => H5
      (by linear_combination x ^ 2 * h)
  have hn3 := L.ne_zero_of_root_ne_zero H4 hn2
  have hn4 : d ≠ 0 := fun h => hn3 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn7 : c ≠ 0 := fun h => H1 (by linear_combination x * h)
  have hn6 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H2) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1) * d * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn6)) (hn8)
  have hn10 : x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = x * I.root (d +
        (-(c ^ 2 * d)) * x ^ 2) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H4 hn9))
  have hn11 : d * x ≠ 0 := by
    rw [show d * x = d * x by ring]
    exact mul_ne_zero (hn4) (hn1)
  refine ⟨⟨⟨⟨H1, H2⟩, hp2.1⟩, H4, hn10⟩, ⟨⟨⟨H4, ⟨H1, H2⟩, H3⟩, hn11⟩, fun _ => hn3,
      fun _ => FunctionHasDerivativeAt.arctanh ic H2 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H4 hn9)
  have hx2 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn8)) (mul_ne_zero (pow_ne_zero _ hn7)
        (pow_ne_zero _ hn1))
  have hs1 := L.root_sq _ H4
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn6)) (hn8)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X3 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X3 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions_holds_real : rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.HoldsForAllExponents .real := rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions_holds_complex : rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule098PowerOfLinearInArccothOverProductOfXSquaredAndSqrtQuadraticBinomialReductionWithoutSelectionConditions_holds_of_laws InterpretationLaws.complex .complex

/-- The unreleased Rubi rule 7.3.4 #148, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts with
  id := rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #148, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #149, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts with
  id := rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #149, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #150, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
  id := rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #150, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") * (env "a" + (env "b" * I.fn
      .arctanh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #151, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
  id := rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #151, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2
          .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") := by
      tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow
      (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" *
      I.fn .arctanh ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z6 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have q6 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q6
  have q2 : x ≠ 0 := right_ne_zero_of_mul q6
  have e6 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 ((sub_eq_add_neg _ _).trans
      (e6.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #152, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts with
  id := rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #152, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #153, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts with
  id := rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #153, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
