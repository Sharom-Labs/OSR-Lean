module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #43: raising `m` by 2. -/
theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions
      rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body
        rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result
      rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hk1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1124r42` with the condition `a ≠ 0`. -/
def rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
    id := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #42: raising `m` by 2. -/
theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions
      rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.result
      rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (e * x) ((-1) * 2
      * p - 3) * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (e * x) ((-1)
      * 2 * p - 3)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * (((-1) * 2 * p - 3) + 1) ≠ 0 := by
    rw [show a * b * e * (((-1) * 2 * p - 3) + 1) = (-2) * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, H5⟩, ?_⟩
  have hn3 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real.off_all_cuts_real
