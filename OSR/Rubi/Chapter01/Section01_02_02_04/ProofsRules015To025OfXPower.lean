module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules025To036OfXPowerTimesQuadraticBinomialTimesQuarticPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #19: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #20: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.2.4 #23: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.result
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hn2, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + b * x ^ 2 + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H9)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
          (inv_ne_zero (H3)))) (H2)⟩, mul_ne_zero (H6) (H2)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 4) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H7)
      (by ring) (rfl)
  have hz1 : f ^ (4 * k1 - 1) = (f ^ k1) ^ 4
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (f * x) ^ (4 * k1 - 1) = (f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * f⁻¹ * ((x ^ k1) ^ 4 * x⁻¹))) 1 (4 * k1 - 1) H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := 4 * (k1 : 𝕜) + -1 * 1) (r := (f ^ k1) ^ 4 * f⁻¹) (4
      * k1 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : f ^ (4 * k1 - 2) = (f ^ k1) ^ 4
      * (f ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hz4 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 4 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hb2 : (f * x) ^ (4 * k1 - 2) = (f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹) := by
    rw [show f * x = f * x by ring, mul_zpow, hz3, hz4]
  have hp6 := L.shift (v := f * x) (e := m + 4 * (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (f * x) m
      * ((f ^ k1) ^ 4 * (f ^ 2)⁻¹ * ((x ^ k1) ^ 4 * (x ^ 2)⁻¹))) 1 (4 * k1 - 2) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) hn1 4 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜)) (r := (x ^ k1) ^ 4) (4 * k1) (hn1)
      (by push_cast; ring) (hz5)
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 4 * (x ^ 2)⁻¹) (4
      * k1 - 2) (hn1)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H8, H9⟩, ⟨hp1.1, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H5) (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H2)))
          (inv_ne_zero (H2)))) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (d + e * x ^ 2) q = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize x ^ k1 = X6 at *
  generalize eD1 : m + 4 * (k1 : 𝕜) + 2 * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
