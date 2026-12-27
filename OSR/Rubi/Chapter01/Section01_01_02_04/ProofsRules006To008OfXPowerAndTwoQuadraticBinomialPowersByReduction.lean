module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1124r26` with the condition `b ≠ 0`. -/
def rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #26: lowering `m` by 4 and raising `p` by 1. -/
theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + (-3)) = P.pow (e * t) m / (e * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (e * t) (m + (-4)) = P.pow (e * t) m / (e * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (e * t) (m + (-3)) = W3 at *
  generalize P.pow (e * t) (m + (-4)) = W4 at *
  generalize P.pow (a + b * t ^ 2) p = W5 at *
  generalize P.pow (c + d * t ^ 2) p = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := p + 1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + 1 + -1) (r := P.pow (c + d
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * (-(b * c) / d) * c * e * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * e * (p + 1) = ((-4) * b * e * (p + 1)
        * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1))
        (hn1)) (pow_ne_zero _ H5)) (H6)
  have hn3 : 4 * (-(b * c) / d) * c * (p + 1) ≠ 0 := by
    rw [show 4 * (-(b * c) / d) * c * (p + 1) = ((-4) * b * (p + 1) * c ^ 2) / (d) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1))
        (pow_ne_zero _ H5)) (H6)
  refine ⟨⟨⟨H7, hp2.1⟩, hp3.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule008XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k1 : 𝕜) / 2)
      * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1) (r := P.pow (-(b * c) / d + b
      * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := p + -1) (r := P.pow (c + d * x ^ 2) p * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c) / d + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c) / d + b * x ^ 2) p * (-(b * c) / d + b * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := p + -1 * 1) (r := P.pow (c + d * x ^ 2) p
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H8, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : -(b * c) / d + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (-(b * c) / d + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) p = X3 at *
  generalize eD1 : -(b * c) / d + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 4 * p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule006XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate_holds_real.off_all_cuts_real
