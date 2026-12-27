module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4112r28` with the condition `f ≠ 0`. -/
def rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #28: raising `m` by 1. -/
theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
        rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.body rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.result rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, Ho1, Ho2, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * (g * I.cos (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (g * I.cos (e + f * x)) ((k2 : 𝕜) / 2) * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * f * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H3)) (hn1)
  have hn3 : b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * b * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination g * h)
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k2 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real
