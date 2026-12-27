module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion
public import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules056To057OfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.4 #35, #36, #55, #56 and #59 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.4 #55, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions : CalculusRule := { rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate with
  id := rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #55, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.conditions
      rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.body rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.result
      rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions, rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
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
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_real : rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_complex : rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule055XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #35, with the conditions on its denominators only: only `c^2 d + e = 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction with
  id := rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #35, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.conditions rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.body rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.result rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions, rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H2, H3⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC
      * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.fn .arctanh (variableC * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn5 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_real : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_complex : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #36, with the conditions on its denominators only: only `c^2 d + e = 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction with
  id := rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #36, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.conditions rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.body rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.result rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions, rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H2, H3⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H9 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, Or.inr hp1.1, H9⟩, ⟨⟨⟨⟨⟨H5, H6⟩, hp2.1⟩, hr1, hn1⟩, ⟨⟨H5, H6⟩, H7⟩,
      hr1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => H5 (by linear_combination variableC * h)
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.fn .arctanh (variableC * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ hn3))
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_real : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_complex : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.4 #56, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions : CalculusRule := { rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate with
  id := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #56, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.conditions
      rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.body rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.result
      rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  have hn1 := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_real : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_complex : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01NondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #59, with the conditions on its denominators only: only `c^2 d + e = 0` and `p ≠ -1` and `b ≠ 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction with
  id := rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #59, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.var "p") (.int (-1)), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.conditions rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.body rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.result rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions, rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2, H3, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl⟩, ?_⟩
  have hn3 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn5 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_real : rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
